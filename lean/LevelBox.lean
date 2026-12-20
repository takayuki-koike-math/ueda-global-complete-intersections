module

public import ANNS.ChapterI.EmbeddedBoundaryGluing
public import ANNS.ChapterI.RegularProjectionBox
public import ANNS.ChapterI.ManifoldSmoothGerms

/-! # Smooth coordinate systems for an oriented regular level -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 7600

namespace ANNS.EmbeddedBoundary
open BoxFormStokes
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ} {x : M}

structure Box (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Type) [TopologicalSpace M] [ChartedSpace E M] (n : ℕ) where
  e : OpenPartialHomeomorph M (Model n)
  fwd : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,Model n) ∞ e e.source
  inv : ContMDiffOn 𝓘(ℝ,Model n) 𝓘(ℝ,E) ∞ e.symm e.target

namespace Box
variable (a b c : Box E M n)

def coord : Model n → Model n := b.e ∘ a.e.symm

def jac (x : M) : ℝ := (fderiv ℝ (a.coord b) (a.e x)).det

theorem smooth : ContDiffOn ℝ ∞ (a.coord b) (a.e.symm.trans b.e).source :=
  contMDiffOn_iff_contDiffOn.mp <| b.fwd.comp
    (a.inv.mono (fun _ h => h.1)) (fun _ h => h.2)

theorem src (ha : x ∈ a.e.source) (hb : x ∈ b.e.source) :
    a.e x ∈ (a.e.symm.trans b.e).source :=
  ⟨a.e.map_source ha,by change a.e.symm (a.e x) ∈ b.e.source; rwa [a.e.left_inv ha]⟩

theorem diff (ha : x ∈ a.e.source) (hb : x ∈ b.e.source) :
    DifferentiableAt ℝ (a.coord b) (a.e x) :=
  ((smooth a b).contDiffAt ((a.e.symm.trans b.e).open_source.mem_nhds (a.src b ha hb))).differentiableAt (by simp)

theorem jac_self (ha : x ∈ a.e.source) : a.jac a x = 1 := by
  have he : a.coord a =ᶠ[𝓝 (a.e x)] id :=
    (a.e.open_target.eventually_mem (a.e.map_source ha)).mono fun _ hz => a.e.right_inv hz
  rw [jac,he.fderiv_eq,fderiv_id]
  exact LinearMap.det_id

theorem jac_comp (ha : x ∈ a.e.source) (hb : x ∈ b.e.source) (hc : x ∈ c.e.source) :
    a.jac c x = b.jac c x * a.jac b x := by
  have he : a.coord c =ᶠ[𝓝 (a.e x)] (b.coord c) ∘ (a.coord b) :=
    ((a.e.symm.trans b.e).open_source.eventually_mem (a.src b ha hb)).mono fun _ hz =>
      congrArg c.e (b.e.left_inv hz.2).symm
  have hm : a.coord b (a.e x) = b.e x := congrArg b.e (a.e.left_inv ha)
  have hb' : DifferentiableAt ℝ (b.coord c) (a.coord b (a.e x)) := by
    rw [hm]; exact b.diff c hb hc
  rw [jac,he.fderiv_eq,fderiv_comp _ hb' (a.diff b ha hb),hm]
  exact LinearMap.det_comp _ _

theorem jac_ne (ha : x ∈ a.e.source) (hb : x ∈ b.e.source) : a.jac b x ≠ 0 :=
  right_ne_zero_of_mul ((a.jac_comp b a ha hb ha).symm.trans (a.jac_self ha) ▸ one_ne_zero)

theorem jac_continuous (ha : x ∈ a.e.source) (hb : x ∈ b.e.source) :
    ContinuousAt (a.jac b) x :=
  ContinuousLinearMap.continuous_det.continuousAt.comp
    (((a.smooth b).contDiffAt ((a.e.symm.trans b.e).open_source.mem_nhds
      (a.src b ha hb))).continuousAt_fderiv (by simp) |>.comp (a.e.continuousAt ha))

end Box
end ANNS.EmbeddedBoundary
#print axioms ANNS.EmbeddedBoundary.Box.jac_comp
#print axioms ANNS.EmbeddedBoundary.Box.jac_continuous
