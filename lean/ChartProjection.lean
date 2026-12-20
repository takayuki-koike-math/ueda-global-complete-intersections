module

public import ANNS.ChapterIII.UnderlyingSmooth

/-! # The real differential of a smooth retraction in arbitrary complex charts -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000

namespace ANNS.ChapterIII.ComplexGeometry.Atlas.Pure
open ComplexTangent

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {AX : Atlas X} {A : Atlas Y} {n m : ℕ}
    (bx : AX.Pure n) (by' : A.Pure m)
    {q : X} {r : Y} {p : X → Y}

theorem coord_differentiableAt {x : X} (hx : x ∈ (bx.coord q).source)
    (hy : p x ∈ (by'.coord r).source)
    (hs : letI := bx.charted
          letI := by'.charted
          ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ,H m) ∞ p x) :
    DifferentiableAt ℝ ((by'.coord r) ∘ p ∘ (bx.coord q).symm) (bx.coord q x) := by
  let := bx.charted
  let := by'.charted
  let := bx.real ∞
  let := by'.real ∞
  have ha : ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ,H n) ∞ (bx.coord q).symm (bx.coord q x) :=
    (contMDiffOn_chart_symm (x := q)).contMDiffAt
      ((bx.coord q).open_target.mem_nhds ((bx.coord q).map_source hx))
  have hb : ContMDiffAt 𝓘(ℝ,H m) 𝓘(ℝ,H m) ∞ (by'.coord r) (p x) :=
    (contMDiffOn_chart (x := r)).contMDiffAt ((by'.coord r).open_source.mem_nhds hy)
  have hc : ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ,H m) ∞ p ((bx.coord q).symm (bx.coord q x)) := by
    rwa [(bx.coord q).left_inv hx]
  have hd : ContMDiffAt 𝓘(ℝ,H m) 𝓘(ℝ,H m) ∞ (by'.coord r)
      ((p ∘ (bx.coord q).symm) (bx.coord q x)) := by
    rwa [Function.comp_apply,(bx.coord q).left_inv hx]
  exact (contMDiffAt_iff_contDiffAt.mp (hd.comp _ (hc.comp _ ha))).differentiableAt (by simp)

theorem coord_retraction {F : Y → X} (hF : A.Regular AX F) {y : Y}
    (hy : y ∈ (by'.coord r).source) (hx : F y ∈ (bx.coord q).source)
    (hs : letI := bx.charted
          letI := by'.charted
          ContMDiffAt 𝓘(ℝ,H n) 𝓘(ℝ,H m) ∞ p (F y))
    (he : ∀ t, p (F t) = t) (v : H m) :
    fderiv ℝ ((by'.coord r) ∘ p ∘ (bx.coord q).symm) (bx.coord q (F y))
      (fderiv ℂ ((bx.coord q) ∘ F ∘ (by'.coord r).symm) (by'.coord r y) v) = v := by
  let c := bx.coord q
  let a := by'.coord r
  let f := c ∘ F ∘ a.symm
  let g := a ∘ p ∘ c.symm
  have hc : ContinuousAt F y ∧ AnalyticAt ℂ f (a y) :=
    (coordinates (by'.admitted r) (bx.admitted q) hy hx).mp (hF y)
  have hfg : g ∘ f =ᶠ[𝓝 (a y)] id := by
    have ht : ContinuousAt (F ∘ a.symm) (a y) :=
      (show ContinuousAt F (a.symm (a y)) from (a.left_inv hy).symm ▸ hc.1).comp
        (a.continuousAt_symm (a.map_source hy))
    have hk : (F ∘ a.symm) (a y) ∈ c.source := by rw [comp_apply,a.left_inv hy]; exact hx
    filter_upwards [a.open_target.mem_nhds (a.map_source hy),
      ht.preimage_mem_nhds (c.open_source.mem_nhds hk)] with z hz hz'
    change F (a.symm z) ∈ c.source at hz'
    change a (p (c.symm (c (F (a.symm z))))) = z
    rw [c.left_inv hz',he,a.right_inv hz]
  have eq : f (a y) = c (F y) := by simp only [f,comp_apply,a.left_inv hy]
  have hg : DifferentiableAt ℝ g (f (a y)) := by
    rw [eq]
    exact bx.coord_differentiableAt by' hx (by rw [he]; exact hy) hs
  have h := hg.hasFDerivAt.comp (a y) (hc.2.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  have hh := h.fderiv
  rw [hfg.fderiv_eq,fderiv_id,eq] at hh
  exact DFunLike.congr_fun hh.symm v

end ANNS.ChapterIII.ComplexGeometry.Atlas.Pure
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.coord_retraction
