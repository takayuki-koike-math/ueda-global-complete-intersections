import IntrinsicNormal
import ProductCharts

/-! # The conormal evaluation in product frames and the normal transition cocycle -/
namespace KT3.IntrinsicNormal
open CategoryTheory TopologicalSpace Filter Set Function
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent.Frame
open ANNS.ChapterIII.ComplexGeometry HolBundle Presentation
open ANNS.ChapterIII.ComplexTangent AnalyticGeometry.Adjunction
open KT3.IdealSequence KT3.SerreRestriction KT3.LaurentFamily
open scoped Topology Classical Manifold ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1))

variable {U V : Opens X} (r : Descent.Frame (sheaf i) U) (s : Descent.Frame (sheaf i) V)
    (y : Y) (hr : i.val.base y ∈ U) (hs : i.val.base y ∈ V)

def readNormal : (normal hi bx by').V y →ₗ[ℂ] ℂ where
  toFun w := (show Module.Dual ℂ ((idealBundle hi bx by').V (i.val.base y)) from
    quotientIso hi bx by' y w) (idealValue hi bx by' r hr)
  map_add' u v := by rw [map_add]; rfl
  map_smul' t v := by rw [map_smul]; rfl

theorem read_project (t : X) (ht : i.val.base y ∈ (bx.coord t).source)
    (v : (TA bx).V (i.val.base y)) :
    readNormal hi bx by' r y hr (project i bx by' y v) =
      grad bx t (Atlas.extend (eqn r)) (i.val.base y)
        ((TA bx).data.read t (i.val.base y) v) :=
  differential_eval hi bx by' y r hr t ht v

theorem read_surjective : Surjective (readNormal hi bx by' r y hr) := by
  apply surjective_of_ne_zero_of_finrank_eq_one (Module.finrank_self ℂ)
  intro hz
  apply IdealSequence.grad_ne hi bx by' y hr r
  apply ContinuousLinearMap.ext
  intro w
  let x : X := i.val.base y
  have h := read_project hi bx by' r y hr x (bx.mem x) ((TA bx).data.write x x w)
  rw [hz,LinearMap.zero_apply,(TA bx).data.read_write (i:=x) (bx.mem x)] at h
  exact h.symm

def coordinate : (normal hi bx by').V y ≃ₗ[ℂ] ℂ := by
  letI := (normal hi bx by').data.finiteDimensional y
  have hs := read_surjective hi bx by' r y hr
  exact LinearEquiv.ofBijective (readNormal hi bx by' r y hr)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (((normal hi bx by').data.rank y).trans (Module.finrank_self ℂ).symm)).mpr hs,hs⟩

theorem change_coordinate (v : (normal hi bx by').V y) :
    coordinate hi bx by' s y hs v =
      Atlas.extend (A := AX) (W := U ⊓ V) (coeff r s inf_le_left inf_le_right)
        (i.val.base y) * coordinate hi bx by' r y hr v := by
  let u : Module.Dual ℂ ((idealBundle hi bx by').V (i.val.base y)) := quotientIso hi bx by' y v
  change u (idealValue hi bx by' s hs) = _ * u (idealValue hi bx by' r hr)
  rw [idealValue_change s r hs hr,map_smul,smul_eq_mul]

open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open KT3.SerreRestriction.StepTwo
variable {J : Type} {O : J → Opens Y} (P : ProductCover i O (q+1))
    {N : Edges O Torus} (hn : P.Normalized N) {j k : J} (hj : y ∈ O j) (hk : y ∈ O k)

def unitCoord (j : J) (hj : y ∈ O j) : (normal hi bx by').V y ≃ₗ[ℂ] ℂ :=
  coordinate hi bx by' (P.frame j) y ((P.trace j y).mpr hj)

include hn in
theorem normal_transition (v : (normal hi bx by').V y) :
    unitCoord hi bx by' y P j hj v =
      transition N j k y * unitCoord hi bx by' y P k hk v := by
  have h : unitCoord hi bx by' y P k hk v =
      P.factor j k (i.val.base y) * unitCoord hi bx by' y P j hj v :=
    change_coordinate hi bx by' (P.frame j) (P.frame k) y
      ((P.trace j y).mpr hj) ((P.trace k y).mpr hk) v
  have ht : transition N j k y ≠ 0 := norm_ne_zero_iff.mp ((point_norm _).trans_ne one_ne_zero)
  rw [h,hn j k y hj hk,mul_inv_cancel_left₀ ht]

include hn in
theorem normal_frame :
    (unitCoord hi bx by' y P k hk).symm 1 =
      transition N j k y • (unitCoord hi bx by' y P j hj).symm 1 := by
  apply (unitCoord hi bx by' y P j hj).injective
  rw [map_smul,LinearEquiv.apply_symm_apply,normal_transition hi bx by' y P hn hj hk,
    LinearEquiv.apply_symm_apply,smul_eq_mul]

end
end KT3.IntrinsicNormal
#print axioms KT3.IntrinsicNormal.read_project
#print axioms KT3.IntrinsicNormal.read_surjective
#print axioms KT3.IntrinsicNormal.change_coordinate
#print axioms KT3.IntrinsicNormal.normal_transition
#print axioms KT3.IntrinsicNormal.normal_frame
