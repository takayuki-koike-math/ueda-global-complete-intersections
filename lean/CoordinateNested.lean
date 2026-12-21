import CoordinateWindow

/-! # Nested coordinate balls and their common ambient product -/
open TopologicalSpace Filter Set Metric
open scoped Classical Topology
noncomputable section
namespace KT3.CoordinateChoice
variable {X Y E F : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MetricSpace E] [MetricSpace F]

variable {f : Y → X} {p : Y} {w : F} {e : OpenPartialHomeomorph X (E × F)}
    {d : OpenPartialHomeomorph Y E} {S : Set X}
namespace Window
variable (D : Window f p w e d S)

def baseOpen : Opens Y :=
  patch d (ball (d p) D.r) isOpen_ball
    (ball_subset_closedBall.trans (D.base.trans inter_subset_left))

def inner : Opens Y :=
  patch d (ball (d p) (D.r/2)) isOpen_ball
    ((ball_subset_ball (half_le_self D.pos.le)).trans
      (ball_subset_closedBall.trans (D.base.trans inter_subset_left)))

theorem center_inner : p ∈ D.inner :=
  (patch_mem d _ _).mpr ⟨D.center,mem_ball_self (half_pos D.pos)⟩

theorem base_mem (y : Y) :
    y ∈ D.baseOpen ↔ y ∈ d.source ∧ d y ∈ ball (d p) D.r :=
  patch_mem d _ _

theorem image_base : d '' (D.baseOpen : Set Y) = ball (d p) D.r :=
  patch_image d _ _

theorem closed_inner [T2Space Y] [ProperSpace E] :
    closure (D.inner : Set Y) ⊆ (D.baseOpen : Set Y) := by
  have h := closedBall_subset_ball (x := d p) (half_lt_self D.pos)
  exact (patch_closure d _ _ (isCompact_closedBall _ _) ball_subset_closedBall
    (h.trans (ball_subset_closedBall.trans (D.base.trans inter_subset_left)))).trans (image_mono h)

theorem closed_base [T2Space Y] [ProperSpace E] :
    closure (D.baseOpen : Set Y) ⊆ f ⁻¹' (D.larger : Set X) :=
  (patch_closure d _ _ (isCompact_closedBall _ _) ball_subset_closedBall
    (D.base.trans inter_subset_left)).trans (image_subset_iff.mpr (D.base.trans inter_subset_right))

variable {R : ℝ} (hR : R ≤ D.r)
include hR

theorem closed_product :
    closedBall (d p) D.r ×ˢ closedBall w R ⊆ e.target ∩ e.symm ⁻¹' (D.larger : Set X) :=
  (box_closed (d p) w hR).trans D.ambient

theorem open_product :
    ball (d p) D.r ×ˢ ball w R ⊆ e.target ∩ e.symm ⁻¹' (D.larger : Set X) :=
  (Set.prod_mono ball_subset_closedBall ball_subset_closedBall).trans (D.closed_product hR)

def outer (hR : R ≤ D.r) : Opens X :=
  patch e (ball (d p) D.r ×ˢ ball w R) (isOpen_ball.prod isOpen_ball)
    ((D.open_product hR).trans inter_subset_left)

theorem outer_le : D.outer hR ≤ D.larger :=
  image_subset_iff.mpr ((D.open_product hR).trans inter_subset_right)

theorem image_outer : e '' (D.outer hR : Set X) = ball (d p) D.r ×ˢ ball w R :=
  patch_image e _ _

theorem closed_outer [T2Space X] [ProperSpace E] [ProperSpace F] :
    closure (D.outer hR : Set X) ⊆ (D.larger : Set X) :=
  (patch_closure e _ _ ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
    ((D.closed_product hR).trans inter_subset_left)).trans
      (image_subset_iff.mpr ((D.closed_product hR).trans inter_subset_right))

theorem footprint [T2Space Y] [ProperSpace E] (hr : 0 < R) (y : Y) :
    f y ∈ D.outer hR ↔ y ∈ D.baseOpen := by
  constructor
  · intro hy
    have hh := D.trace y (D.outer_le hR hy)
    have hm := (patch_mem e _ _).mp hy
    rw [hh.2] at hm
    exact (D.base_mem y).mpr ⟨hh.1,hm.2.1⟩
  · intro hy
    have he : f y ∈ D.larger := D.closed_base (subset_closure hy)
    apply (patch_mem e _ _).mpr
    rw [(D.trace y he).2]
    exact ⟨D.src he,((D.base_mem y).mp hy).2,mem_ball_self hr⟩

end Window

end KT3.CoordinateChoice
end
#print axioms KT3.CoordinateChoice.Window.center_inner
#print axioms KT3.CoordinateChoice.Window.image_base
#print axioms KT3.CoordinateChoice.Window.closed_inner
#print axioms KT3.CoordinateChoice.Window.closed_base
#print axioms KT3.CoordinateChoice.Window.closed_product
#print axioms KT3.CoordinateChoice.Window.image_outer
#print axioms KT3.CoordinateChoice.Window.closed_outer
#print axioms KT3.CoordinateChoice.Window.footprint
