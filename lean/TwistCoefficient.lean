import TwistGenerator

/-! # The ordered top form generates the twisted line on each display -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection Bidegree.FiberHodge
open ComplexTangent Atlas
open scoped TensorProduct Classical Topology
open KT3.CanonicalDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.DolbeaultExt
noncomputable section

variable {X : TopCat.{0}} {A : Atlas X} {m : ℕ}
    {M : Serre.Coefficients A} {E : HolBundle.Object A 1}
    (b : A.Pure m) (e : M ≅ E.sheaf) {U V : Opens X}


def topCoeff (n : ℕ) : Bidegree.Alg n →ₗ[ℂ] ℂ :=
  (exteriorBasis n).coord (code (fullIndex n) (emptyIndex n))

theorem topCoeff_topWord (n : ℕ) : topCoeff n (topWord n) = 1 := by
  simp [topCoeff,topWord,monomial_basis,Module.Basis.coord_apply]

theorem topCoeff_smul {n : ℕ} {v : Bidegree.Alg n} (hv : ofType n 0 v) :
    topCoeff n v • topWord n = v := by
  obtain ⟨c,hc⟩ := top_scalar hv
  rw [← topWord_eq] at hc
  rw [hc,map_smul,topCoeff_topWord,smul_eq_mul,mul_one]

theorem encodeTwist_injective (U : Opens X) {s t : sec (Serre.twist b M) U}
    (h : encodeTwist b e U s = encodeTwist b e U t) : s = t :=
  (twistKernel b e U).injective (Subtype.ext h)

theorem encodeTwist_closed (s : sec (Serre.twist b M) U) :
    (dualPresentation E).dbar U m 0 (encodeTwist b e U s) = 0 :=
  (twistKernel b e U s).property

variable (a : (dualPresentation E).Display)
  (h : U ≤ a.base) (s : sec (Serre.twist b M) U)

theorem encodeTwist_type {x : X} (ha : x ∈ a.base) (hu : x ∈ U) :
    ofType a.dim 0 (Form.point (encodeTwist b e U s) a x 0) := by
  have he : m = a.dim := (b _).symm.trans (Atlas.dim_eq a.admitted (a.source ha))
  exact he ▸ Form.point_degree (encodeTwist b e U s) a ha hu 0

def coefficient (h : U ≤ a.base) (s : sec (Serre.twist b M) U) : A.Ring U :=
  A.ofGood U (fun y => topCoeff a.dim (Form.point (encodeTwist b e U s) a y 0))
    (fun _ hx => Form.good_point a (encodeTwist b e U s)
      (encodeTwist_closed b e s) (h hx) hx 0 _)

include h in
theorem coefficient_point {x : X} (hu : x ∈ U) :
    (coefficient b e a h s).val ⟨x,hu⟩ • topWord a.dim =
      Form.point (encodeTwist b e U s) a x 0 :=
  topCoeff_smul (encodeTwist_type b e a s (h hu) hu)

/-- Multiplication by the coordinate on every subopen recovers the section.
This includes the empty subopen and needs no choice of a local frame there. -/
theorem expand : s = coefficient b e a h s • resM h (generator b e a) := by
  apply encodeTwist_injective b e U
  apply Form.point_ext
  intro d x hd hu i
  rw [Form.point_change _ d a hd (h hu) hu i,Form.point_change _ d a hd (h hu) hu i]
  simp only [Fin.sum_univ_one]
  rw [encodeTwist_smul b e _ _ a (h hu) hu 0,encodeTwist_res b e h,
    Form.point_restrict _ a h (h hu) hu 0,generator_point b e a (h hu) 0,coefficient_point b e a h s hu]

theorem coefficient_unique (f : A.Ring U) :
    coefficient b e a h (f • resM h (generator b e a)) = f := by
  apply Subtype.ext
  funext x
  change topCoeff a.dim (Form.point (encodeTwist b e U (f • resM h (generator b e a))) a x 0) =
    f.val x
  rw [encodeTwist_smul b e f _ a (h x.property) x.property 0,encodeTwist_res b e h,
    Form.point_restrict _ a h (h x.property) x.property 0,generator_point b e a (h x.property),
    map_smul,topCoeff_topWord,smul_eq_mul,mul_one]

end
end KT3.DolbeaultExt
#print axioms KT3.DolbeaultExt.expand
#print axioms KT3.DolbeaultExt.coefficient_unique