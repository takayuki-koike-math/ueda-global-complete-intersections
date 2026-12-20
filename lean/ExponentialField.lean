import DiskInverse
import MovingEquation
import LocalDisk

/-! # The vertical derivative of a smooth local normal exponential -/

namespace ANNS.NormalTube
open Bundle NormalGeometry Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 770000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 65536

variable {F E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y M : Type} [TopologicalSpace Y] [ChartedSpace F Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : NativeMetric E M} {i : Y → M} [FiniteDimensional ℝ E]

local notation "JY" => 𝓘(ℝ,F)
local notation "JM" => 𝓘(ℝ,E)
local notation "JT" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E)
local notation "JD" => ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,ℂ)



section Partial

variable [IsManifold 𝓘(ℝ,F) ∞ Y]

omit [FiniteDimensional ℝ E] in
/-- Differentiate only in the fiber coordinate. Local coordinates on the base
show continuity with respect to both arguments, even before restriction to
a possibly nonsmooth parameter space. -/
theorem partial_continuousAt {f : Y × ℂ → E} {q : Y × ℂ}
    (hf : ContMDiffAt JD JM ∞ f q) :
    ContinuousAt (fun r : Y × ℂ => fderiv ℝ (fun z => f (r.1,z)) r.2) q := by
  let a := chartAt F q.1
  let e := fun r : Y × ℂ => (a r.1,r.2)
  let d := fun r : F × ℂ => (a.symm r.1,r.2)
  have hq : q.1 ∈ a.source := mem_chart_source _ _
  have he : ContinuousAt e q :=
    ((a.continuousAt hq).comp (f := Prod.fst) continuousAt_fst).prodMk_nhds continuousAt_snd
  have hr : d (e q) = q := Prod.ext (a.left_inv hq) rfl
  have hd : ContMDiffAt 𝓘(ℝ,F × ℂ) JD ∞ d (e q) := by
    have ha := (contMDiffOn_chart_symm (I := JY) (x := q.1) (n := ∞)).contMDiffAt
      (a.open_target.mem_nhds (a.map_source hq))
    exact (ha.comp (e q) contDiff_fst.contMDiff.contMDiffAt).prodMk
      contDiff_snd.contMDiff.contMDiffAt
  have h : ContDiffAt ℝ ∞ (f ∘ d) (e q) := by
    have hf' : ContMDiffAt JD JM ∞ f (d (e q)) := by rwa [hr]
    exact contMDiffAt_iff_contDiffAt.mp (hf'.comp _ hd)
  have hg : ContinuousAt
      (fun r => (fderiv ℝ (f ∘ d) (e r)).comp (ContinuousLinearMap.inr ℝ F ℂ)) q :=
    ((h.continuousAt_fderiv (by simp)).comp he).clm_comp continuousAt_const
  apply hg.congr_of_eventuallyEq
  have ht : ∀ᶠ r in 𝓝 (e q), ContDiffAt ℝ 1 (f ∘ d) r :=
    (h.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  filter_upwards [he.eventually ht,continuousAt_fst.eventually (a.open_source.eventually_mem hq)]
    with r hdiff hm
  have hs : (fun z => f (r.1,z)) = (f ∘ d) ∘ (fun z => (a r.1,z)) := by
    funext z
    simp only [comp_apply,d,a.left_inv hm]
  symm
  rw [hs]
  exact ((hdiff.differentiableAt (by simp)).hasFDerivAt.comp r.2
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) (a r.1) r.2)).fderiv.symm

end Partial

namespace AngularFrame
variable (V : AngularFrame g F i) (T : DiskTube g F i)

include T in
theorem exponentialMap_avoid [T2Space M] (y : Y) (z : ℂ) (hn : z ≠ 0) (hb : ‖z‖ ≤ T.bound) :
    V.exponentialMap (y,z) ∉ range i := by
  rintro ⟨p,hp⟩
  have h := V.exponentialMap_radius T (q := (y,z)) hb
  rw [← hp,T.radius_image] at h
  exact hn (norm_eq_zero.mp h.symm)

variable (c : OpenPartialHomeomorph M E) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)

include hc in
theorem field_hasFDerivAt (y : Y) (z : ℂ)
    (hs : ContMDiffAt JD JM ∞ V.exponentialMap (y,z))
    (hm : V.exponentialMap (y,z) ∈ c.source) :
    HasFDerivAt (fun w => c (V.exponentialMap (y,w)))
      (fderiv ℝ (fun w => c (V.exponentialMap (y,w))) z) z := by
  have hd : ContMDiffAt 𝓘(ℝ,ℂ) JD ∞ (fun w => (y,w)) z :=
    contMDiffAt_const.prodMk contMDiffAt_id
  have h1 := (contMDiffAt_of_mem_maximalAtlas hc hm).comp (y,z) hs
  have h : ContDiffAt ℝ ∞ (fun w => c (V.exponentialMap (y,w))) z :=
    contMDiffAt_iff_contDiffAt.mp (h1.comp z (f := fun w => (y,w)) hd)
  exact (h.differentiableAt (by simp)).hasFDerivAt

include hc in
theorem field_continuousOn [IsManifold 𝓘(ℝ,F) ∞ Y]
    {Z : Type} [TopologicalSpace Z] {R : ℝ} (center : Z → Y) (hcenter : Continuous center)
    (hs : ∀ y z, ‖z‖ < R → ContMDiffAt JD JM ∞ V.exponentialMap (center y,z))
    (hm : ∀ y z, ‖z‖ < R → V.exponentialMap (center y,z) ∈ c.source) :
    ContinuousOn (fun p : Z × ℂ =>
      fderiv ℝ (fun w => c (V.exponentialMap (center p.1,w))) p.2) (KT3.Normal.cylinder Z R) := by
  intro p hp
  have hr := mem_ball_zero_iff.mp hp.2
  have h := (contMDiffAt_of_mem_maximalAtlas hc (hm p.1 p.2 hr)).comp
    (center p.1,p.2) (hs p.1 p.2 hr)
  exact ((partial_continuousAt h).comp (f := fun q : Z × ℂ => (center q.1,q.2))
    ((hcenter.comp continuous_fst).prodMk continuous_snd).continuousAt).continuousWithinAt

end AngularFrame
end
end ANNS.NormalTube

#print axioms ANNS.NormalTube.partial_continuousAt
#print axioms ANNS.NormalTube.AngularFrame.exponentialMap_avoid
#print axioms ANNS.NormalTube.AngularFrame.field_hasFDerivAt
#print axioms ANNS.NormalTube.AngularFrame.field_continuousOn
