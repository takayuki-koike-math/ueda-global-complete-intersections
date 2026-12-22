import DPTView

/-! # Division along a flag in degrees at least the degree of the cut -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert.Third
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open Tangent AnalyticGeometry KodairaEmbedding



open Filter Set ComplexTangent Down.Bertini
open scoped Topology

variable {X : Type}

open KT3.CI.DP.Hilbert.Graded
variable {B : Series X} {T S : Stage} {i : T.X → X} {m n k : ℕ}

variable [T2Space T.X] [CompactSpace T.X] {p : X → ℂ}

omit [T2Space T.X] [CompactSpace T.X] in
theorem restrict_zero {k : ℕ} {f : B.R k →ₗ[ℂ] Rk T k}
    (ef : ∀ u y, encode T k (f u) y = 0 ↔ u.val (i y) = 0) (u : B.R k) :
    f u = 0 ↔ u.val ∈ van B i k := by
  rw [mem_van,and_iff_right u.property]
  constructor
  · intro h y
    exact (ef u y).mp (by rw [h,map_zero,Pi.zero_apply])
  intro h
  apply encode_injective T k
  rw [map_zero]
  exact funext fun y => (ef u y).mpr (h y)

theorem View.divide_add (v : View B T i)
    (C : Cut S (⟨T.X,T.A,Line.power T.L m⟩ : Stage) n)
    (g : T.L.data.Metric) (hg : g.IsPositive) (hp : p ∈ B.R m)
    (hz : ∀ y, p (i y) = 0 ↔ y ∈ Set.range C.i.val.base)
    (hr : Regular B (van B i) m p) (k : ℕ) :
    van B (i ∘ C.i.val.base) (k+m) ≤ cut B (van B i) m p (k+m) := by
  let _ := finite_global (Line.power T.L k)
  let _ := finite_global (Line.power T.L (k+m))
  obtain ⟨f,_,ef⟩ := v (k+m)
  obtain ⟨e,he,ee⟩ := v k
  let P : B.R k →ₗ[ℂ] B.R (k+m) :=
    (LinearMap.mul ℂ (X → ℂ) p).restrict (p := B.R k) (q := B.R (k+m))
      (fun _ hw => B.mul hp hw)
  let F := f.comp P
  have ker : LinearMap.ker F = LinearMap.ker e := by
    ext w
    rw [LinearMap.mem_ker,LinearMap.mem_ker,restrict_zero ee]
    change f (P w) = 0 ↔ _
    rw [restrict_zero ef]
    refine ⟨hr k w.val w.property,fun h => mem_van.mpr ⟨(P w).property,fun y => ?_⟩⟩
    change p (i y) * w.val (i y) = 0
    rw [(mem_van.mp h).2 y,mul_zero]
  have inc : LinearMap.range F ≤ along T (k+m) C.i.val.base := by
    rintro _ ⟨w,rfl⟩
    refine (mem_along _ _ _ _).mpr (fun y => (ef (P w) _).mpr ?_)
    change p (i (C.i.val.base y)) * w.val _ = 0
    rw [(hz _).mpr ⟨y,rfl⟩,zero_mul]
  have eq : LinearMap.range F = along T (k+m) C.i.val.base := by
    apply Submodule.eq_of_le_of_finrank_le inc
    have a := F.finrank_range_add_finrank_ker
    have b := e.finrank_range_add_finrank_ker
    rw [ker] at a
    rw [LinearMap.range_eq_top.mpr he,finrank_top] at b
    have d := restrict_kernel (T := T) C g hg (k+m)
    rw [ite_eq_left (Nat.le_add_left _ _),Nat.add_sub_cancel] at d
    exact d.trans (le_of_eq (Nat.add_right_cancel (b.trans a.symm)))
  intro u hu
  obtain ⟨h,h'⟩ := mem_van.mp hu
  let U : B.R (k+m) := ⟨u,h⟩
  have hf : f U ∈ LinearMap.range F := by
    rw [eq,mem_along]
    exact fun y => (ef U _).mpr (h' y)
  obtain ⟨w,hw⟩ := hf
  refine cut_add.mpr ⟨w.val,w.property,(restrict_zero ef (U - P w)).mp ?_⟩
  rw [map_sub,sub_eq_zero]
  exact hw.symm

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.restrict_zero
#print axioms KT3.CI.DP.Hilbert.Third.View.divide_add
