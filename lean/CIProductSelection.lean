import CIProduct
import UedaTypeLinearization.LocalExtension.CompactWidths

/-! # Three nested base balls and a common transverse width -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Classical Topology
noncomputable section
namespace KT3.CI
open CoordinateChoice
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {n r : ℕ} {p : Y} {T : Opens X} {w : X → H r}

open Metric
namespace Product
variable (D : Product i n r p T w)

abbrev outer : Opens Y := D.box.baseOpen
abbrev middle : Opens Y := D.box.inner

def inner : Opens Y :=
  patch D.d (ball (D.d p) ((D.box.r/2)/2)) isOpen_ball
    ((ball_subset_ball (half_le_self (half_pos D.box.pos).le)).trans
      ((ball_subset_ball (half_le_self D.box.pos.le)).trans
        (ball_subset_closedBall.trans (D.box.base.trans inter_subset_left))))

theorem center_inner : p ∈ D.inner :=
  (patch_mem D.d _ _).mpr ⟨D.box.center,mem_ball_self (half_pos (half_pos D.box.pos))⟩

theorem closed_inner [T2Space Y] :
    closure (D.inner : Set Y) ⊆ (D.middle : Set Y) := by
  have h := closedBall_subset_ball (x := D.d p) (half_lt_self (half_pos D.box.pos))
  exact (patch_closure D.d _ _ (isCompact_closedBall _ _) ball_subset_closedBall
    (h.trans ((ball_subset_ball (half_le_self D.box.pos.le)).trans
      (ball_subset_closedBall.trans (D.box.base.trans inter_subset_left))))).trans (image_mono h)

theorem closed_middle [T2Space Y] :
    closure (D.middle : Set Y) ⊆ (D.outer : Set Y) := D.box.closed_inner

theorem center_d : D.d p = 0 := by
  have hm : i.val.base p ∈ D.box.larger := by
    have hb := (D.box.base (mem_closedBall_self D.box.pos.le)).2
    change i.val.base (D.d.symm (D.d p)) ∈ D.box.larger at hb
    rwa [D.d.left_inv D.box.center] at hb
  have he : Slice.blocks n r (D.c (i.val.base p)) = (D.d p,0) := (D.box.trace p hm).2
  rw [D.center,map_zero] at he
  exact congrArg Prod.fst he.symm

theorem outer_ball : D.d '' (D.outer : Set Y) = ball 0 D.box.r := by
  rw [← D.center_d]
  exact D.box.image_base

theorem middle_ball : D.d '' (D.middle : Set Y) = ball 0 (D.box.r/2) := by
  rw [← D.center_d]
  exact patch_image _ _ _

theorem inner_ball : D.d '' (D.inner : Set Y) = ball 0 ((D.box.r/2)/2) := by
  rw [← D.center_d]
  exact patch_image _ _ _

end Product

/-- Compactness applied to the innermost balls retains a common positive
width for all the larger products. -/
theorem select_products [CompactSpace Y] [T2Space Y] {T : Y → Opens X}
    {w : Y → X → H r} (P : ∀ p : Y, Product i n r p (T p) (w p)) :
    ∃ (m : ℕ) (g : Fin m → Y) (R : ℝ), 0 < R ∧ (∀ j, R < (P (g j)).box.r) ∧
      (⨆ j, (P (g j)).inner) = ⊤ ∧ (⨆ j, (P (g j)).middle) = ⊤ ∧
      (⨆ j, (P (g j)).outer) = ⊤ ∧ Function.Injective g := by
  obtain ⟨t,R,hR,hcover,hwidth⟩ := Ueda.Extension.exists_finite_subcover_with_width
    univ isCompact_univ (fun y => ((P y).inner : Set Y)) (fun y => (P y).inner.isOpen)
    (fun y _ => mem_iUnion.mpr ⟨y,(P y).center_inner⟩)
    (fun y => (P y).box.r) (fun y => (P y).box.pos)
  let e := Fintype.equivFin ↥t
  let g := fun j => (e.symm j).val
  have h (y : Y) : ∃ j, y ∈ (P (g j)).inner := by
    obtain ⟨q,hq⟩ := mem_iUnion.mp (hcover (mem_univ y))
    obtain ⟨hm,hp⟩ := mem_iUnion.mp hq
    exact ⟨e ⟨q,hm⟩,by unfold g; rw [e.symm_apply_apply]; exact hp⟩
  refine ⟨_,g,R,hR,fun j => hwidth _ (e.symm j).property,top_unique ?_,top_unique ?_,
    top_unique ?_,Subtype.val_injective.comp e.symm.injective⟩
  · exact fun y _ => Opens.mem_iSup.mpr (h y)
  · intro y _
    obtain ⟨j,hj⟩ := h y
    exact Opens.mem_iSup.mpr ⟨j,(P (g j)).closed_inner (subset_closure hj)⟩
  · intro y _
    obtain ⟨j,hj⟩ := h y
    exact Opens.mem_iSup.mpr ⟨j,(P (g j)).closed_middle (subset_closure
      ((P (g j)).closed_inner (subset_closure hj)))⟩

end KT3.CI
end
#print axioms KT3.CI.Product.center_inner
#print axioms KT3.CI.Product.closed_inner
#print axioms KT3.CI.Product.closed_middle
#print axioms KT3.CI.Product.center_d
#print axioms KT3.CI.Product.outer_ball
#print axioms KT3.CI.Product.middle_ball
#print axioms KT3.CI.Product.inner_ball
#print axioms KT3.CI.select_products
