import ANNS.ChapterIII.ProductCharts
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Coordinate neighborhoods with control up to their boundary -/
open TopologicalSpace Filter Set Metric
open scoped Classical Topology
noncomputable section
namespace KT3.CoordinateChoice
variable {X Y E F : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MetricSpace E] [MetricSpace F]

variable (e : OpenPartialHomeomorph X E)

theorem radius {x : X} (hx : x ∈ e.source) {U : Set X} (h : U ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ closedBall (e x) r ⊆ e.target ∩ e.symm ⁻¹' U := by
  have he := e.map_source hx
  have hh : e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    (e.continuousAt_symm he).preimage_mem_nhds (by rwa [e.left_inv hx])
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (e.open_target.mem_nhds he) hh)
  exact ⟨r / 2,half_pos hr,(closedBall_subset_ball (half_lt_self hr)).trans hb⟩

def patch (B : Set E) (ho : IsOpen B) (ht : B ⊆ e.target) : Opens X :=
  ⟨e.symm '' B,e.symm.isOpen_image_of_subset_source ho ht⟩

variable {B C : Set E} (ho : IsOpen B) (ht : B ⊆ e.target)

theorem patch_mem {x : X} :
    x ∈ patch e B ho ht ↔ x ∈ e.source ∧ e x ∈ B := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨e.map_target (ht hz),by rwa [e.right_inv (ht hz)]⟩
  · rintro ⟨hx,h⟩
    exact ⟨e x,h,e.left_inv hx⟩

theorem patch_image : e '' (patch e B ho ht : Set X) = B :=
  e.symm.symm_image_image_of_subset_source ht

theorem patch_closure [T2Space X] (hk : IsCompact C) (hs : B ⊆ C) (hc : C ⊆ e.target) :
    closure (patch e B ho ht : Set X) ⊆ e.symm '' C :=
  closure_minimal (image_mono hs) (hk.image_of_continuousOn (e.continuousOn_symm.mono hc)).isClosed

theorem box_closed (z : E) (w : F) {r s : ℝ} (h : s ≤ r) :
    closedBall z r ×ˢ closedBall w s ⊆ closedBall (z,w) r := by
  intro p hp
  rw [mem_closedBall,Prod.dist_eq,max_le_iff]
  exact ⟨hp.1,le_trans (mem_closedBall.mp hp.2) h⟩

theorem on_branch {f : Y → X} (hf : Topology.IsInducing f) {p : Y} {D : Y → Prop}
    (h : ∀ᶠ y in 𝓝 p, D y) :
    ∀ᶠ x in 𝓝 (f p), ∀ y, f y = x → D y := by
  rw [hf.nhds_eq_comap] at h
  exact eventually_comap.mp h

end KT3.CoordinateChoice
end
#print axioms KT3.CoordinateChoice.radius
#print axioms KT3.CoordinateChoice.patch_mem
#print axioms KT3.CoordinateChoice.patch_image
#print axioms KT3.CoordinateChoice.patch_closure
#print axioms KT3.CoordinateChoice.box_closed
#print axioms KT3.CoordinateChoice.on_branch
