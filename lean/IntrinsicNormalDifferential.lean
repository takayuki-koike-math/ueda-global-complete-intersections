import IntrinsicNormalFrames
import ResiduePatch

/-! # The conormal differential in any coordinates and any local frame -/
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

local notation "J" => charts hi bx by'
local notation "B" => idealBundle hi bx by'
local notation "L" => divisor hi bx by'
local notation "D" => differential hi bx by'

variable (y : Y) {U : Opens X} (r : Descent.Frame (sheaf i) U)
    (hr : i.val.base y ∈ U) (t : X) (ht : i.val.base y ∈ (bx.coord t).source)

include ht in
theorem differential_eval (v : (TA bx).V (i.val.base y)) :
    (show Module.Dual ℂ ((B).V (i.val.base y)) from D y v) (idealValue hi bx by' r hr) =
      grad bx t (Atlas.extend (eqn r)) (i.val.base y)
        ((TA bx).data.read t (i.val.base y) v) := by
  let x : X := i.val.base y
  let j := idx hi bx by' x
  let a := generator hi bx by' j
  let f := Atlas.extend (A := AX) (W := (J).U j ⊓ U)
    (coeff a r inf_le_left inf_le_right)
  have h : x ∈ (J).U j := mem hi bx by' x
  have hg := grad_product bx (Atlas.extend_good (eqn a) h)
    (show AX.Good f x from Atlas.extend_good _ ⟨h,hr⟩) (IdealSequence.zero y h a)
    (op_eq a r h hr) ht
  rw [idealValue_change r a hr h,map_smul,eval_generator hi bx by' j h,
    read_idx hi bx by' y,hg]
  rw [smul_apply,grad_change bx (Atlas.extend_good (eqn a) h) ht (bx.mem x),
    change_read bx ht (bx.mem x)]

theorem read_differential (j : (J).I) (hj : i.val.base y ∈ (J).U j)
    (ht : i.val.base y ∈ (bx.coord t).source) (v : (TA bx).V (i.val.base y)) :
    (L).data.read j (i.val.base y) (D y v) 0 =
      grad bx t (Atlas.extend (eqn (generator hi bx by' j))) (i.val.base y)
        ((TA bx).data.read t (i.val.base y) v) :=
  (eval_generator hi bx by' j hj (D y v)).symm.trans
    (differential_eval hi bx by' y (generator hi bx by' j) hj t ht v)

open Atlas

theorem differential_holomorphic :
    ((TA bx).data.pullObject (ResidueStalks.immersion hi).regular).data.IsMap
      ((L).data.pullObject (ResidueStalks.immersion hi).regular).data D := by
  let f := (ResidueStalks.immersion hi).regular
  apply (((TA bx).data.pullObject f).data.map_iff ((L).data.pullObject f).data).mpr
  apply BundleSections.compatible_of_good
  intro s z hs
  let t : X := i.val.base z
  let j := idx hi bx by' t
  have h : i.val.base z ∈ (J).U j := mem hi bx by' t
  apply (pull_good L f (i := j) (y := z) h _).mpr
  apply good_pi.mpr
  intro k
  rw [Subsingleton.elim k 0]
  have h₁ := (pull_good (TA bx) f (i := t) (y := z) (bx.mem t) s).mp hs
  have h₂ := grad_good bx (Atlas.extend_good (eqn (generator hi bx by' j)) h) (bx.mem t)
  apply ((h₂.comp (f z)).clm_apply h₁).congr
  filter_upwards [(f z).1.eventually (((J).U j).isOpen.eventually_mem h),
    (f z).1.eventually ((bx.coord t).open_source.eventually_mem (bx.mem t))] with w hw he
  exact (read_differential hi bx by' w t j hw he (s w)).symm

end
end KT3.IntrinsicNormal
#print axioms KT3.IntrinsicNormal.differential_eval
#print axioms KT3.IntrinsicNormal.read_differential
#print axioms KT3.IntrinsicNormal.differential_holomorphic
