import CIProductSelection

/-! # Open products over the middle patches and extension over their closures -/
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
variable (D : Product i n r p T w) {R : ℝ}

/-- Extension domain with the full radius in both factors. -/
abbrev extensionDomain : Opens X := D.box.outer (le_refl D.box.r)

theorem extension_le : D.extensionDomain ≤ T :=
  fun _ hx => D.box.sub (D.box.outer_le le_rfl hx)

theorem extension_closure [T2Space X] :
    closure (D.extensionDomain : Set X) ⊆ (T : Set X) :=
  (D.box.closed_outer le_rfl).trans D.box.sub

theorem extension_trace [T2Space Y] (y : Y) :
    i.val.base y ∈ D.extensionDomain ↔ y ∈ D.outer :=
  D.box.footprint le_rfl D.box.pos y

theorem extension_image :
    Slice.blocks n r '' (D.c '' (D.extensionDomain : Set X)) =
      (D.d '' (D.outer : Set Y)) ×ˢ ball (0 : H r) D.box.r := by
  rw [Set.image_image,D.outer_ball,← D.center_d]
  exact D.box.image_outer le_rfl

theorem room (hR : R < D.box.r) :
    closedBall (D.d p) (D.box.r/2) ×ˢ closedBall (0 : H r) R ⊆
      ball (D.d p) D.box.r ×ˢ ball (0 : H r) D.box.r :=
  Set.prod_mono (closedBall_subset_ball (half_lt_self D.box.pos)) (closedBall_subset_ball hR)

theorem chart_room (hR : R < D.box.r) :
    closedBall (D.d p) (D.box.r/2) ×ˢ closedBall (0 : H r) R ⊆
      (splitChart n r D.c).target :=
  (D.room hR).trans ((D.box.open_product le_rfl).trans inter_subset_left)

/-- A common transverse radius can be chosen by the finite selection
theorem, independently of all orders of the defining systems. -/
def domain (hR : R < D.box.r) : Opens X :=
  patch (splitChart n r D.c) (ball (D.d p) (D.box.r/2) ×ˢ ball (0 : H r) R)
    (isOpen_ball.prod isOpen_ball)
    ((Set.prod_mono ball_subset_closedBall ball_subset_closedBall).trans (D.chart_room hR))

theorem domain_extension (hR : R < D.box.r) : D.domain hR ≤ D.extensionDomain :=
  image_mono ((Set.prod_mono ball_subset_closedBall ball_subset_closedBall).trans (D.room hR))

theorem domain_closure [T2Space X] (hR : R < D.box.r) :
    closure (D.domain hR : Set X) ⊆ (D.extensionDomain : Set X) :=
  (patch_closure (splitChart n r D.c) _ _
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
    (D.chart_room hR)).trans (image_mono (D.room hR))

theorem domain_src (hR : R < D.box.r) {x : X} (hx : x ∈ D.domain hR) : x ∈ D.c.source :=
  D.box.src (D.box.outer_le le_rfl (D.domain_extension hR hx))

theorem domain_image (hR : R < D.box.r) :
    Slice.blocks n r '' (D.c '' (D.domain hR : Set X)) =
      (D.d '' (D.middle : Set Y)) ×ˢ ball (0 : H r) R := by
  rw [Set.image_image,D.middle_ball,← D.center_d]
  exact patch_image (splitChart n r D.c) _ _

theorem domain_trace [T2Space Y] (hR : R < D.box.r) (h : 0 < R) (y : Y) :
    i.val.base y ∈ D.domain hR ↔ y ∈ D.middle := by
  constructor
  · intro hy
    have ht := D.trace ((D.extension_trace y).mp (D.domain_extension hR hy))
    have hm := ((patch_mem (splitChart n r D.c) _ _).mp hy).2
    change Slice.blocks n r (D.c (i.val.base y)) ∈
      ball (D.d p) (D.box.r/2) ×ˢ ball (0 : H r) R at hm
    rw [ht.2.2] at hm
    exact (patch_mem D.d _ _).mpr ⟨ht.2.1,hm.1⟩
  · intro hy
    have ht := D.trace (D.closed_middle (subset_closure hy))
    apply (patch_mem (splitChart n r D.c) _ _).mpr
    refine ⟨ht.1,?_⟩
    change Slice.blocks n r (D.c (i.val.base y)) ∈ _
    rw [ht.2.2]
    exact ⟨((patch_mem D.d _ _).mp hy).2,mem_ball_self h⟩

/-- Coordinates expressed using the actual representative of the sections. -/
theorem prescribed_image (hR : R < D.box.r) :
    (fun x => (Slice.first n r (D.c x),w x)) '' (D.domain hR : Set X) =
      (D.d '' (D.middle : Set Y)) ×ˢ ball (0 : H r) R := by
  rw [← D.domain_image hR,Set.image_image]
  refine Set.image_congr fun x hx => ?_
  rw [← D.last x (D.domain_src hR hx)]
  rfl

end Product

end KT3.CI
end
#print axioms KT3.CI.Product.extension_le
#print axioms KT3.CI.Product.extension_closure
#print axioms KT3.CI.Product.extension_trace
#print axioms KT3.CI.Product.extension_image
#print axioms KT3.CI.Product.room
#print axioms KT3.CI.Product.chart_room
#print axioms KT3.CI.Product.domain_extension
#print axioms KT3.CI.Product.domain_closure
#print axioms KT3.CI.Product.domain_src
#print axioms KT3.CI.Product.domain_image
#print axioms KT3.CI.Product.domain_trace
#print axioms KT3.CI.Product.prescribed_image
