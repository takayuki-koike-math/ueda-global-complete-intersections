import IdealSelection

/-! # The chosen data give the product cover and its extension domains -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Classical Topology
noncomputable section
namespace KT3.LocalChoice
open IdealSequence SerreRestriction StepTwo DivisorSystem CoordinateChoice
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {n : ℕ} {p : Y} {G T : Opens X}
    {b : Descent.Frame (sheaf i) G}

open ResidueStalks
namespace Selection
variable (D : Selection i n T)

theorem base_ball (j : Fin D.m) :
    (D.localData j).d '' (D.U j : Set Y) =
      Metric.ball ((D.localData j).d (D.g j)) (D.localData j).box.r :=
  (D.localData j).box.image_base

theorem split_image (j : Fin D.m) :
    scalarBlocks n '' ((D.localData j).c '' (D.W j : Set X)) =
      ((D.localData j).d '' (D.U j : Set Y)) ×ˢ Metric.ball (0 : ℂ) D.R := by
  rw [D.base_ball,Set.image_image]
  exact (D.localData j).box.image_outer (D.smaller j).le

theorem source (j : Fin D.m) : (D.W j : Set X) ⊆ (D.localData j).c.source :=
  fun _ h => (D.localData j).box.src (D.small j h)

theorem subset_frame (j : Fin D.m) : D.W j ≤ D.G (D.g j) :=
  (D.small j).trans (D.included j)

theorem projects (j : Fin D.m) (x : X) (hx : x ∈ D.W j) :
    (Slice.blocks n 1 ((D.localData j).c x)).1 ∈ (D.localData j).d '' (D.U j : Set Y) := by
  have he : scalarBlocks n ((D.localData j).c x) ∈
      scalarBlocks n '' ((D.localData j).c '' (D.W j : Set X)) := ⟨_,⟨x,hx,rfl⟩,rfl⟩
  rw [D.split_image] at he
  exact he.1

variable [T2Space Y]

def product : ProductCover i D.U n where
  W := D.W
  frame j := VolumeFrame.shrink (D.frame (D.g j)) (D.subset_frame j)
  c j := (D.localData j).c
  d j := (D.localData j).d
  ambient j := (D.localData j).ambient
  axis j := (D.localData j).axis
  src := D.source
  sub j y hy := (((D.localData j).box.base_mem y).mp hy).1
  trace j := (D.localData j).box.footprint (D.smaller j).le D.pos
  last j x hx :=
    (Patch.eqn_shrink (D.frame (D.g j)) (D.subset_frame j) hx).self_of_nhds.trans
      ((D.localData j).last x (D.source j hx))
  first j y hy := congrArg Prod.fst
    ((D.localData j).box.trace y ((D.localData j).box.closed_base (subset_closure hy))).2
  projects := D.projects

def extension : D.product.Extension (fun j => (D.inner j : Set Y)) where
  inner j := (D.localData j).box.closed_inner
  larger := D.larger
  frame j := VolumeFrame.shrink (D.frame (D.g j)) (D.included j)
  contains j _ h := (D.localData j).box.closed_base h
  ambient j := (D.localData j).box.src
  base j y h := ((D.localData j).box.trace y ((D.localData j).box.closed_base h)).1
  agrees j _ h h' :=
    (Patch.eqn_shrink (D.frame (D.g j)) (D.included j) h).self_of_nhds.trans
      (Patch.eqn_shrink (D.frame (D.g j)) (D.subset_frame j) h').self_of_nhds.symm

theorem hasProducts : D.product.HasProducts D.R := D.split_image

theorem unitFrames : D.product.UnitFrames :=
  D.product.inherit_unit D.frame D.unit D.g D.subset_frame (fun _ => rfl)

theorem firstOrder : D.product.FirstOrder :=
  D.product.firstOrder_of_unit D.unitFrames

end Selection

end KT3.LocalChoice
end
#print axioms KT3.LocalChoice.Selection.split_image
#print axioms KT3.LocalChoice.Selection.product
#print axioms KT3.LocalChoice.Selection.extension
#print axioms KT3.LocalChoice.Selection.hasProducts
#print axioms KT3.LocalChoice.Selection.unitFrames
#print axioms KT3.LocalChoice.Selection.firstOrder
