import ANNS.ChapterI.ChartScalarReconstruction

/-! # Gluing coordinate differential forms on an open part of a manifold

A branch may live on just a subdomain of an integration chart. Compatibility
is the pullback rule on common points. Reconstruct the tangent-space values
using any available branch, and set them to zero where no branch is defined.
-/
namespace KT3.SerreTube
open Filter Topology ANNS ANNS.ManifoldExteriorDerivative ANNS.ChartScalarReconstruction
open scoped ContDiff Manifold Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {p : ℕ}

structure LocalBranch (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (p : ℕ) where
  c : OpenPartialHomeomorph M E
  hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M
  T : Set E
  openT : IsOpen T
  target : T ⊆ c.target
  value : E → E [⋀^Fin p]→L[ℝ] ℂ
  smooth : ContDiffOn ℝ ∞ value T

namespace LocalBranch

def At (B : LocalBranch E M p) (x : M) := x ∈ B.c.source ∧ B.c x ∈ B.T

def Agrees (B D : LocalBranch E M p) : Prop :=
  ∀ y ∈ B.T, D.At (B.c.symm y) →
    B.value y = FormPullback.pullback (B.c.symm.trans D.c) D.value y

variable {I : Type*} (B : I → LocalBranch E M p)

def glue : Section (E := E) (M := M) p :=
  fun x => if h : ∃ j, (B j).At x then
    reconstruct (B h.choose).c (B h.choose).value x else 0

variable (h : ∀ j k, (B j).Agrees (B k))

include h in
theorem coordinate_glue (j : I) {y : E} (hy : y ∈ (B j).T) :
    coordinate (B j).c (glue B) y = (B j).value y := by
  have ht := (B j).target hy
  have hx : ∃ k, (B k).At ((B j).c.symm y) :=
    ⟨j,(B j).c.map_target ht,by rwa [(B j).c.right_inv ht]⟩
  let k := hx.choose
  have hk : (B k).At ((B j).c.symm y) := hx.choose_spec
  have hyk : y ∈ ((B j).c.symm.trans (B k).c).source := ⟨ht,hk.1⟩
  have hz : (B j).c.symm.trans (B k).c y ∈ (B k).c.target := (B k).c.map_source hk.1
  have e : coordinate (B j).c (glue B) y =
      coordinate (B j).c (reconstruct (B k).c (B k).value) y := by
    unfold coordinate glue
    rw [dite_eq_left hx]
  rw [e,coordinate_transition _ _ (B j).hc (B k).hc _ hyk,
    coordinate_section (B k).c (B k).hc _ hz]
  exact (h j k y hy hk).symm

include h in
theorem germ (j : I) {y : E} (hy : y ∈ (B j).T) :
    coordinate (B j).c (glue B) =ᶠ[𝓝 y] (B j).value := by
  filter_upwards [(B j).openT.mem_nhds hy] with z hz
  exact coordinate_glue B h j hz

include h in
theorem smooth_glue (c : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    {y : E} (hy : y ∈ c.target) (hx : ∃ k, (B k).At (c.symm y)) :
    ContDiffAt ℝ ∞ (coordinate c (glue B)) y := by
  obtain ⟨k,hk⟩ := hx
  let e := c.symm.trans (B k).c
  have he : y ∈ e.source := ⟨hy,hk.1⟩
  have hs := SmoothChartLocalLp.transition_smooth c (B k).c hc (B k).hc
  let U := e.source ∩ e ⁻¹' (B k).T
  have ho : IsOpen U := hs.continuousOn.isOpen_inter_preimage e.open_source (B k).openT
  have hu : y ∈ U := ⟨he,hk.2⟩
  have hp := FormPullback.pullback_smooth e (B k).value ho
    (hs.mono Set.inter_subset_left) (B k).smooth (fun _ hz => hz.2)
  apply (hp.contDiffAt (ho.mem_nhds hu)).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hu] with z hz
  rw [coordinate_transition _ _ hc (B k).hc _ hz.1,coordinate_glue B h k hz.2]
  rfl

end LocalBranch
end
end KT3.SerreTube
#print axioms KT3.SerreTube.LocalBranch.germ
#print axioms KT3.SerreTube.LocalBranch.smooth_glue
