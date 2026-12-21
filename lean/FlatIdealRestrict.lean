import FlatIdealChange
import NormalPicardUnit
import VolumeFrame

/-! # Preservation of parallel conormal frames on the finite product cover -/

open CategoryTheory TopologicalSpace Filter Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open Descent Descent.Frame KT3.IdealSequence KT3.ResidueStalks
open scoped Topology Classical
namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n)
    {G : Y → Opens X} (b : ∀ p, Frame (sheaf i) (G p))

theorem inherit_unit (hu : ∀ p q y, i.val.base y ∈ G p → i.val.base y ∈ G q →
    ‖LinePull.coeffAt b p q (i.val.base y)‖ = 1)
    (g : J → Y) (h : ∀ j, P.W j ≤ G (g j))
    (he : ∀ j, P.frame j = VolumeFrame.shrink (b (g j)) (h j)) :
    P.UnitFrames := by
  intro j k y hj hk
  have hj' := (P.trace j y).mpr hj
  have hk' := (P.trace k y).mpr hk
  let T := P.W j ⊓ P.W k
  let V := G (g j) ⊓ G (g k)
  have m : T ≤ V := inf_le_inf (h j) (h k)
  let x : T := ⟨i.val.base y,hj',hk'⟩
  let z : V := ⟨x.val,m x.property⟩
  let s : AX.Ring V := coeff (b (g j)) (b (g k)) inf_le_left inf_le_right
  let t : AX.Ring T := coeff (P.frame j) (P.frame k) inf_le_left inf_le_right
  have et : t = resR (X := AX.object.space.toRingedSpace) m s := by
    unfold t s
    rw [he j,he k]
    exact FlatIdeal.narrow (b (g j)) (b (g k)) inf_le_left inf_le_right m
  have ef : P.factor j k x.val = LinePull.coeffAt b (g j) (g k) x.val :=
    (Atlas.extend_eq t x).trans ((Atlas.value (A := AX) (W := T) t x).symm.trans
      ((congrArg (AX.object.value x) et).trans ((AX.object.value_res m s x).trans
        ((Atlas.value (A := AX) (W := V) s z).trans (Atlas.extend_eq s z).symm))))
  exact (congrArg norm ef).trans (hu (g j) (g k) y (h j hj') (h k hk'))

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.inherit_unit
