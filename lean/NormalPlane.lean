module

public import NormalDisk
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Fibrewise length-preserving coordinates in real codimension two -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.NormalTube

open Bundle NormalGeometry
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 65536
variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
    {Y M : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "JM" => 𝓘(ℝ,E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M

variable (g : NativeMetric E M) {i : Y → M}

/-- An abstract real metric plane has orthonormal coordinates in the complex plane. -/
theorem metric_plane {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (b : InnerProductSpace.Core ℝ V) (h : Module.finrank ℝ V = 2) :
    ∃ e : ℂ ≃ₗ[ℝ] V, ∀ z, Real.sqrt (b.inner (e z) (e z)) = ‖z‖ := by
  let : InnerProductSpace.Core ℝ V := b
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ V := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ V)
  let e := (stdOrthonormalBasis ℝ ℂ).equiv (stdOrthonormalBasis ℝ V)
    (finCongr (Complex.finrank_real_complex.trans h.symm))
  exact ⟨e.toLinearEquiv,fun z => e.norm_map z⟩

variable (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 2)

include hi hdim in
theorem finrank_perpendicular (y : Y) : Module.finrank ℝ (perpendicular g F i y) = 2 := by
  have ht : Module.finrank ℝ (tangentImage F E i y) = Module.finrank ℝ F := by
    exact LinearMap.finrank_range_of_inj (f := (mfderiv 𝓘(ℝ,F) JM i y).toLinearMap)
      (hi.isImmersion.mfderiv_injective (by simp) y)
  have hh := (tangentImage F E i y).finrank_quotient_add_finrank
  rw [(representative g (F:=F) (i:=i) y).finrank_eq,ht] at hh
  change _ + _ = Module.finrank ℝ E at hh
  rw [hdim,add_comm (Module.finrank ℝ F)] at hh
  exact Nat.add_right_cancel hh

@[instance_reducible] def normalCore (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F Y]
    (i : Y → M) (y : Y) : InnerProductSpace.Core ℝ (perpendicular g F i y) where
  inner v w := g.inner (i y) v.val w.val
  conj_inner_symm v w := g.symm (i y) w.val v.val
  re_inner_nonneg v := by
    change 0 ≤ g.inner (i y) v.val v.val
    by_cases hv : v.val = 0
    · simp [hv]
    exact (g.pos _ _ hv).le
  add_left x y z := by simp
  smul_left x y c := by simp
  definite x hx := by
    apply Subtype.ext
    by_contra hn
    exact (g.pos _ _ hn).ne' hx

/-- Assemble the chosen linear coordinates on each normal plane into a bijection. -/
def planeEquiv (L : ∀ y, ℂ ≃ₗ[ℝ] ↥(perpendicular g F i y)) :
    (Y × ℂ) ≃ normalSet g F i where
  toFun p := ⟨(p.1,⟨i p.1,(L p.1 p.2).val⟩), rfl,
    (mem_perpendicular g _ _).mp (L p.1 p.2).property⟩
  invFun v := (v.val.1, (L v.val.1).symm
    ⟨v.val.2.snd,(mem_perpendicular g _ _).mpr v.property.2⟩)
  left_inv p := Prod.ext rfl ((L p.1).symm_apply_apply p.2)
  right_inv := by
    rintro ⟨⟨y,⟨x,v⟩⟩,he,hv⟩
    change x = i y at he
    subst x
    let w : ↥(perpendicular g F i y) := ⟨v,(mem_perpendicular g _ _).mpr hv⟩
    apply Subtype.ext
    exact congrArg (fun u : ↥(perpendicular g F i y) =>
      (y,(⟨i y,u.val⟩ : TM))) ((L y).apply_symm_apply w)

include hi hdim in
/-- The coordinates preserve base point and normal length. They need not depend
continuously on the base point. -/
theorem exists_plane :
    ∃ e : (Y × ℂ) ≃ normalSet g F i,
      (∀ p, (e p).val.1 = p.1) ∧ ∀ p, normalLength g (e p) = ‖p.2‖ := by
  choose L hL using fun y =>
    metric_plane (normalCore g F i y) (finrank_perpendicular g hi hdim y)
  exact ⟨planeEquiv g L,fun _ => rfl,fun p => hL p.1 p.2⟩

end ANNS.NormalTube

#print axioms ANNS.NormalTube.metric_plane
#print axioms ANNS.NormalTube.finrank_perpendicular
#print axioms ANNS.NormalTube.normalCore
#print axioms ANNS.NormalTube.planeEquiv
#print axioms ANNS.NormalTube.exists_plane