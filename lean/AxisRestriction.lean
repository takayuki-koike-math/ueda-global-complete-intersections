import AxisRestrictionHol
import ProjectionMixed

/-! # Restriction of the ambient and projected forms in the integration charts -/
namespace KT3.SerreRestriction
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ManifoldExteriorDerivative
open StructureDual CanonicalDual IdealSequence SerreTube KahlerOne
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}}
    [CompactSpace X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes

open KT3.Normal MovingChart

open ANNS.ChapterIII ANNS.ManifoldFormMaps NormalCover Set
namespace StepTwo

variable (j : chartIndex bx) {p y : Y}
    (hp : y ∈ (by'.coord p).source) (hj : i.val.base y ∈ (PoleChart.chosen bx j).source)

include hp hj in
theorem axis_smooth :
    ContDiffAt ℝ ∞ (PoleChart.chosen bx j ∘ i.val.base ∘ (by'.coord p).symm) (by'.coord p y) := by
  let := bx.charted
  let := bx.real ∞
  let a := by'.coord p
  let c := PoleChart.chosen bx j
  let x : X := i.val.base y
  let d := bx.coord x
  let f := d ∘ i.val.base ∘ a.symm
  let τ := d.symm.trans c
  have hf : AnalyticAt ℂ f (a y) :=
    ((Atlas.coordinates (by'.admitted p) (bx.admitted x) hp (bx.mem x)).mp
      (Atlas.regular_of_morphism i y)).2
  have hm : f (a y) ∈ τ.source := by
    have h : f (a y) = d x := by simp only [f,Function.comp_apply,a.left_inv hp]; rfl
    rw [h]
    exact ⟨d.map_source (bx.mem x),show d.symm (d x) ∈ c.source from mem_of_eq_of_mem (d.left_inv (bx.mem x)) hj⟩
  have hτ := (SmoothChartLocalLp.transition_smooth d c (ScalarSection.smooth_coord bx x)
    (PoleChart.chart_mem bx j)).contDiffAt (τ.open_source.mem_nhds hm)
  have ht : ContinuousAt (i.val.base ∘ a.symm) (a y) :=
    (Atlas.regular_of_morphism i).continuous.continuousAt.comp (a.continuousAt_symm (a.map_source hp))
  have hx : (i.val.base ∘ a.symm) (a y) ∈ d.source := by
    rw [Function.comp_apply,a.left_inv hp]
    exact bx.mem x
  refine (hτ.comp _ (hf.contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [ht.preimage_mem_nhds (d.open_source.mem_nhds hx)] with z hz
  exact congrArg c (d.left_inv hz).symm

include hp hj in
theorem mixed_axis (w : HolOne bx) :
    letI := bx.charted
    letI := by'.charted
    let a := by'.coord p
    let c := PoleChart.chosen bx j
    FormPullback.pullback (c ∘ i.val.base ∘ a.symm)
        (coordinate c (mixed bx w)) (a y) =
      coordinate a (mixed by' (KahlerOne.sections i bx by' w)) (a y) := by
  let := bx.charted
  let := bx.real ∞
  let := by'.charted
  let a := by'.coord p
  let c := PoleChart.chosen bx j
  let x : X := i.val.base y
  let d := bx.coord x
  let f := c ∘ i.val.base ∘ a.symm
  let τ := c.symm.trans d
  have hf : DifferentiableAt ℝ f (a y) :=
    (axis_smooth j hp hj).differentiableAt (by simp)
  have hm : f (a y) ∈ τ.source := by
    have h : f (a y) = c x := by simp only [f,Function.comp_apply,a.left_inv hp]; rfl
    rw [h]
    exact ⟨c.map_source hj,show c.symm (c x) ∈ d.source from mem_of_eq_of_mem (c.left_inv hj) (bx.mem x)⟩
  have hτ : DifferentiableAt ℝ τ (f (a y)) :=
    ((SmoothChartLocalLp.transition_smooth c d (PoleChart.chart_mem bx j)
      (ScalarSection.smooth_coord bx x)).contDiffAt (τ.open_source.mem_nhds hm)).differentiableAt
        (by simp)
  have ht : ContinuousAt (i.val.base ∘ a.symm) (a y) :=
    (Atlas.regular_of_morphism i).continuous.continuousAt.comp (a.continuousAt_symm (a.map_source hp))
  have hx : (i.val.base ∘ a.symm) (a y) ∈ c.source := by
    rw [Function.comp_apply,a.left_inv hp]
    exact hj
  have he : d ∘ i.val.base ∘ a.symm =ᶠ[𝓝 (a y)] τ ∘ f := by
    filter_upwards [ht.preimage_mem_nhds (c.open_source.mem_nhds hx)] with z hz
    exact congrArg d (c.left_inv hz).symm
  refine Eq.trans ?_ (mixed_axis_hol i bx by' w hp (bx.mem x))
  change (coordinate c (mixed bx w) (f (a y))).compContinuousLinearMap (fderiv ℝ f (a y)) =
    (coordinate d (mixed bx w) ((d ∘ i.val.base ∘ a.symm) (a y))).compContinuousLinearMap
      (fderiv ℝ (d ∘ i.val.base ∘ a.symm) (a y))
  rw [coordinate_transition c d (PoleChart.chart_mem bx j) (ScalarSection.smooth_coord bx x)
    (mixed bx w) hm,he.eq_of_nhds,he.fderiv_eq,fderiv_comp _ hτ hf]
  rfl

variable [T2Space X] [CompactSpace Y] [ConnectedSpace Y] [T2Space Y]
  (gy : Fundamental.Metric by')

include hp hj in
theorem projected_axis (v : Space gy) :
    letI := bx.charted
    letI := by'.charted
    let a := by'.coord p
    let c := PoleChart.chosen bx j
    FormPullback.pullback (c ∘ i.val.base ∘ a.symm)
        (coordinate c (Projected.connection hi gx gy v)) (a y) =
      coordinate a (mixedSpace gy v) (a y) := by
  let := bx.charted
  let := bx.real ∞
  let := by'.charted
  let := by'.real ∞
  let a := by'.coord p
  let c := PoleChart.chosen bx j
  let x : X := i.val.base y
  let f := c ∘ i.val.base ∘ a.symm
  let g := a ∘ projection hi gx by' ∘ c.symm
  have hf : DifferentiableAt ℝ f (a y) :=
    (axis_smooth j hp hj).differentiableAt (by simp)
  have hfx : f (a y) = c x := by simp only [f,Function.comp_apply,a.left_inv hp]; rfl
  have hg : DifferentiableAt ℝ g (c x) := by
    have hy : projection hi gx by' (c.symm (c x)) ∈ a.source := by
      rw [c.left_inv hj,projection_image]
      exact hp
    have hs : ContMDiffAt 𝓘(ℝ,H (q+1+1)) 𝓘(ℝ,H (q+1)) ∞
        (projection hi gx by') (c.symm (c x)) := by
      rw [c.left_inv hj]
      exact projection_smooth hi gx by' y
    exact (pullback_chart_smooth (PoleChart.chart_mem bx j)
      (ScalarSection.smooth_coord by' p) (c.map_source hj) hy hs).differentiableAt (by simp)
  have ht : ContinuousAt (i.val.base ∘ a.symm) (a y) :=
    (Atlas.regular_of_morphism i).continuous.continuousAt.comp (a.continuousAt_symm (a.map_source hp))
  have hx : (i.val.base ∘ a.symm) (a y) ∈ c.source := by
    rw [Function.comp_apply,a.left_inv hp]
    exact hj
  have he : g ∘ f =ᶠ[𝓝 (a y)] id := by
    filter_upwards [ht.preimage_mem_nhds (c.open_source.mem_nhds hx),
      a.open_target.mem_nhds (a.map_source hp)] with z hz hz'
    change a (projection hi gx by' (c.symm (c (i.val.base (a.symm z))))) = z
    change i.val.base (a.symm z) ∈ c.source at hz
    rw [c.left_inv hz,projection_image,a.right_inv hz']
  have hd : fderiv ℝ (g ∘ f) (a y) = fderiv ℝ id (a y) := he.fderiv_eq
  rw [fderiv_comp _ (show DifferentiableAt ℝ g (f (a y)) by rw [hfx]; exact hg)
    hf,hfx,fderiv_id] at hd
  have hm : g (c x) = a y := by rw [← hfx]; exact he.eq_of_nhds
  let T := metricTube hi gx by'
  have hr : T.radius (i.val.base y) ≤ T.bound / 2 := by
    rw [T.radius_image]
    exact (half_pos T.pos).le
  have hk : coordinate c (Projected.connection hi gx gy v) (c x) =
      FormPullback.pullback g (coordinate a (mixedSpace gy v)) (c x) :=
    (Projected.coordinate_germ hi gx by' (mixedSpace gy) v j p hr hj
      (by rw [projection_image]; exact hp)).eq_of_nhds
  intro _ _
  change (coordinate c (Projected.connection hi gx gy v) (f (a y))).compContinuousLinearMap
      (fderiv ℝ f (a y)) = _
  rw [hfx,hk,FormPullback.pullback,hm]
  ext u
  exact congrArg (coordinate a (mixedSpace gy v) (a y))
    (funext fun k => DFunLike.congr_fun hd (u k))

end StepTwo
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.StepTwo.axis_smooth
#print axioms KT3.SerreRestriction.StepTwo.mixed_axis
#print axioms KT3.SerreRestriction.StepTwo.projected_axis
