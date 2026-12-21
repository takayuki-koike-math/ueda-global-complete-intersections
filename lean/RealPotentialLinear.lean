import RealPotentialCharts
import LinearTurns

/-! # The differential identity extends from a real basis to every parameter -/

namespace KT3.LaurentFamily.Potential
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ManifoldExteriorDerivative ANNS.ChartScalarReconstruction
open StructureDual SerreTube
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

open Step2Flat Set
open scoped ComplexConjugate

open KahlerOne
variable {Y : TopCat.{0}} [T2Space Y] [CompactSpace Y] {A : Atlas Y} {q : ℕ}
    {b : A.Pure (q+1)} (g : Fundamental.Metric b) (η : Space g)
    {J : Type} {O : J → Opens Y}

theorem differential_of_basis {ι : Type} (B : Module.Basis ι ℝ (Space g))
    (d : ι → Potential O) (hd : ∀ i, Differential g (B i) (d i)) (η : Space g) :
    Differential g η ((LinearPotentials.ofBasis B d).atForm η) := by
  let := b.charted
  let D := LinearPotentials.ofBasis B d
  intro j t y hj hy
  let x := b.coord t y
  let L : Space g →ₗ[ℝ] H (q+1) → ℝ :=
    { toFun := fun v z => D.p j ((b.coord t).symm z) v
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  let P : Space g →ₗ[ℝ] H (q+1) → ℂ :=
    { toFun := fun v z => HodgeGauge.factor * (L v z : ℂ)
      map_add' := by
        intro v w
        funext z
        rw [map_add,Pi.add_apply,Complex.ofReal_add,mul_add]
        rfl
      map_smul' := by
        intro a v
        funext z
        simp only [map_smul,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,RingHom.id_apply,
          Complex.real_smul]
        exact mul_left_comm _ _ _ }
  let M : Space g →ₗ[ℝ] Step2Flat.Form (H (q+1)) 1 :=
    { toFun := fun v => coordinate (b.coord t) (mixedSpace g v) x
      map_add' := by intro v w; rw [map_add]; rfl
      map_smul' := by intro v w; rw [map_smul]; rfl }
  have hp (v : Space g) (h : ContDiffAt ℝ ∞ (L v) x) : DifferentiableAt ℝ (P v) x :=
    (scaled_smooth h).differentiableAt (by simp)
  change ContDiffAt ℝ ∞ (L η) x ∧ dc (P η) x = M η
  have hm : η ∈ Submodule.span ℝ (range B) := by rw [B.span_eq]; trivial
  induction hm using Submodule.span_induction with
  | mem v h =>
    obtain ⟨i,rfl⟩ := h
    have h := hd i
    rw [← LinearPotentials.at_basis B d i] at h
    exact h j t y hj hy
  | zero =>
    rw [map_zero,map_zero,map_zero]
    exact ⟨contDiffAt_const,by rw [dc,fderiv_zero,Pi.zero_apply,map_zero]⟩
  | add v w _ _ hv hw =>
    rw [map_add,map_add,map_add,← hv.2,← hw.2]
    refine ⟨hv.1.add hw.1,?_⟩
    rw [dc,((hp v hv.1).hasFDerivAt.add (hp w hw.1).hasFDerivAt).fderiv,map_add]
    rfl
  | smul a v _ hv =>
    rw [map_smul,map_smul,map_smul,← hv.2]
    refine ⟨hv.1.const_smul a,?_⟩
    rw [dc,((hp v hv.1).hasFDerivAt.const_smul a).fderiv,map_smul]
    rfl

end
end KT3.LaurentFamily.Potential
#print axioms KT3.LaurentFamily.Potential.differential_of_basis
