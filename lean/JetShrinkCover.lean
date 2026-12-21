import JetRigidity
import FlatExtensionNarrow

/-! # Restricting a product cover in the base variables alone -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open KT3.IdealSequence KT3.Primitive KT3.ResidueStalks
attribute [local instance] OrderedCech.has_ext
open scoped Classical Topology

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n)
    {V : J → Opens Y} (small : ∀ j, closure (V j : Set Y) ⊆ (U j : Set Y))
    {j k : J} {p : Y} {N : Edges U Torus}

def innerPatch (V : J → Opens Y) (j : J) : Opens X where
  carrier := {x | x ∈ P.W j ∧ P.projectBase j x ∈ V j}
  is_open' := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [(P.W j).isOpen.mem_nhds hx.1,
      (P.regular hx.1).1 ((V j).isOpen.mem_nhds hx.2)] with y hy hy' using ⟨hy,hy'⟩

theorem innerPatch_le (V : J → Opens Y) (j : J) : P.innerPatch V j ≤ P.W j :=
  fun _ hx => hx.1

include small in
theorem base_sub (j : J) : V j ≤ U j := fun _ hy => small j (subset_closure hy)

def shrinkBase (small : ∀ j, closure (V j : Set Y) ⊆ (U j : Set Y)) :
    ProductCover i V n where
  W := P.innerPatch V
  frame j := VolumeFrame.shrink (P.frame j) (P.innerPatch_le V j)
  c := P.c
  d := P.d
  ambient := P.ambient
  axis := P.axis
  src j _ hx := P.src j hx.1
  sub j _ hp := P.sub j (base_sub small j hp)
  trace j y := by
    constructor
    · intro hx
      have hp := (P.trace j y).mp hx.1
      exact (P.retract hp) ▸ (show P.projectBase j (i.val.base y) ∈ V j from hx.2)
    · intro hy
      have hu := base_sub small j hy
      exact ⟨(P.trace j y).mpr hu,by rw [P.retract hu]; exact hy⟩
  last j x hx :=
    (Patch.eqn_shrink (P.frame j) (P.innerPatch_le V j) hx).self_of_nhds.trans (P.last j x hx.1)
  first j y hy := P.first j y (base_sub small j hy)
  projects j x hx := ⟨P.projectBase j x,hx.2,(P.project hx.1).2⟩

theorem shrink_w {x : X} (hx : x ∈ (P.shrinkBase small).W j) :
    (P.shrinkBase small).w j =ᶠ[𝓝 x] P.w j :=
  Patch.eqn_shrink (P.frame j) (P.innerPatch_le V j) hx

theorem shrink_factor {x : X} (hx : x ∈ (P.shrinkBase small).W j ⊓
    (P.shrinkBase small).W k) :
    (P.shrinkBase small).factor j k x = P.factor j k x := by
  let Q := P.shrinkBase small
  have h : Q.W j ⊓ Q.W k ≤ P.W j ⊓ P.W k := inf_le_inf (P.innerPatch_le V j) (P.innerPatch_le V k)
  let a : AX.Ring (P.W j ⊓ P.W k) := Descent.Frame.coeff (P.frame j) (P.frame k)
    inf_le_left inf_le_right
  let b : AX.Ring (Q.W j ⊓ Q.W k) := Descent.Frame.coeff (Q.frame j) (Q.frame k)
    inf_le_left inf_le_right
  have e : AX.object.space.presheaf.map (homOfLE h).op a = b := by
    change Descent.Frame.resR h (Descent.Frame.val (P.frame j) inf_le_left
      (Descent.Frame.vec (P.frame k) inf_le_right 1)) = _
    rw [← Descent.Frame.val_res,← Descent.Frame.vec_res,map_one]
    rfl
  exact (Atlas.extend_eq b ⟨_,hx⟩).trans
    ((congrArg (fun t : AX.Ring (Q.W j ⊓ Q.W k) => t.val ⟨_,hx⟩) e.symm).trans
      (Atlas.extend_eq a ⟨_,h hx⟩).symm)

/-- The original charts and equations give extensions past the closures
of the new base patches. -/
def shrink_extension {R : J → Set Y} (inner : ∀ j, closure (R j) ⊆ (V j : Set Y)) :
    (P.shrinkBase small).Extension R where
  inner := inner
  larger := P.W
  frame := P.frame
  contains j y hy := (P.trace j y).mpr (small j hy)
  ambient := P.src
  base j _ hy := P.sub j (small j hy)
  agrees _ _ _ hx := (P.shrink_w small hx).self_of_nhds.symm

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.shrinkBase
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.shrink_w
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.shrink_factor
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.shrink_extension
