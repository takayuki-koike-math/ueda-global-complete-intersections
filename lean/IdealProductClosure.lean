import IdealProduct

/-! # Actual open balls, closed product domains, and the extended equations -/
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

theorem center_zero (j : Fin D.m) : (D.localData j).d (D.g j) = 0 := by
  let B := (D.localData j).box
  have hm : i.val.base (D.g j) ∈ B.larger := by
    have hb := (B.base (Metric.mem_closedBall_self B.pos.le)).2
    change i.val.base ((D.localData j).d.symm ((D.localData j).d (D.g j))) ∈ B.larger at hb
    rwa [(D.localData j).d.left_inv B.center] at hb
  have he : scalarBlocks n ((D.localData j).c (i.val.base (D.g j))) =
      ((D.localData j).d (D.g j),0) := (B.trace _ hm).2
  rw [(D.localData j).center,map_zero] at he
  exact congrArg Prod.fst he.symm

theorem base_centered (j : Fin D.m) :
    (D.localData j).d '' (D.U j : Set Y) =
      Metric.ball (0 : H n) (D.localData j).box.r := by
  rw [D.base_ball,D.center_zero]

theorem inner_centered (j : Fin D.m) :
    (D.localData j).d '' (D.inner j : Set Y) =
      Metric.ball (0 : H n) ((D.localData j).box.r / 2) := by
  rw [← D.center_zero j]
  exact patch_image _ _ _

theorem closure_inside [T2Space X] (j : Fin D.m) :
    closure (D.W j : Set X) ⊆ (D.larger j : Set X) :=
  (D.localData j).box.closed_outer (D.smaller j).le

theorem closed_image (j : Fin D.m) :
    Metric.closedBall (0 : H n) (D.localData j).box.r ×ˢ Metric.closedBall (0 : ℂ) D.R ⊆
      (splitChart n (D.localData j).c).target ∩
        (splitChart n (D.localData j).c).symm ⁻¹' (D.larger j : Set X) := by
  rw [← D.center_zero j]
  exact (D.localData j).box.closed_product (D.smaller j).le

theorem closed_base (j : Fin D.m) :
    Metric.closedBall (0 : H n) (D.localData j).box.r ⊆ (D.localData j).d.target := by
  rw [← D.center_zero j]
  exact (D.localData j).box.base.trans inter_subset_left

variable [T2Space Y]

theorem larger_equation (j : Fin D.m) (x : X) (hx : x ∈ D.larger j) :
    Atlas.extend (eqn (D.extension.frame j)) x = Slice.last n 1 (D.product.c j x) 0 :=
  (Patch.eqn_shrink (D.frame (D.g j)) (D.included j) hx).self_of_nhds.trans
    ((D.localData j).last x ((D.localData j).box.src hx))

theorem convex (j : Fin D.m) : Convex ℝ (D.product.d j '' (D.U j : Set Y)) := by
  change Convex ℝ ((D.localData j).d '' _)
  rw [D.base_centered]
  exact convex_ball _ _

omit [T2Space Y] in
theorem inhabited (j : Fin D.m) : (D.U j : Set Y).Nonempty :=
  ⟨_,D.contains j⟩

end Selection

end KT3.LocalChoice
end
#print axioms KT3.LocalChoice.Selection.center_zero
#print axioms KT3.LocalChoice.Selection.base_centered
#print axioms KT3.LocalChoice.Selection.inner_centered
#print axioms KT3.LocalChoice.Selection.closure_inside
#print axioms KT3.LocalChoice.Selection.closed_image
#print axioms KT3.LocalChoice.Selection.closed_base
#print axioms KT3.LocalChoice.Selection.larger_equation
#print axioms KT3.LocalChoice.Selection.convex
