import ProjectionMixed
import GermFrame

/-! # Parallel frames for the actual projected connection on the half-radius tube -/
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
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes


open KT3.Normal MovingChart


open ANNS.ManifoldSimplexCurrents ANNS.ManifoldFormMaps ANNS.ChapterIII
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

namespace Projected

variable [T2Space Y] (gy : Fundamental.Metric by') (v : Space gy)

variable (w : HolOne bx) (j : NormalCover.chartIndex bx) {x : X}
    (hx : radius hi gx by' x ≤ bound hi gx by' / 2)
    (hj : letI := bx.charted
          x ∈ ((centers bx).chart j).source)

include hx hj in
theorem local_frame_of_primitives
    (hu : letI := by'.charted
          let y := projection hi gx by' x
          let d := by'.coord y
          ∃ f : H (q+1) → ℂ, f (d y) = 0 ∧ ∀ᶠ z in 𝓝 (d y),
            AnalyticAt ℂ f z ∧ coordinate d (mixedSpace gy v) z = dc (skew f) z)
    (hw : letI := bx.charted
          let e := bx.coord x
          ∃ f : H (q+1+1) → ℂ, f (e x) = 0 ∧ ∀ᶠ z in 𝓝 (e x),
            AnalyticAt ℂ f z ∧ coordinate e (mixed bx w) z = dc (skew f) z)
    (a : ℂ) (ha : ‖a‖ = 1) :
    letI := bx.charted
    let c := (centers bx).chart j
    ∃ U, IsOpen U ∧ c x ∈ U ∧ U ⊆ c.target ∧
      ∃ T : TubeFrame U (coordinate c (connection hi gx gy v))
        (-(coordinate c (mixed bx w))), T.ε (c x) = a := by
  let := by'.charted
  let := by'.real ∞
  let := bx.charted
  let := bx.real ∞
  intro c
  let y := projection hi gx by' x
  let d := by'.coord y
  let e := bx.coord x
  let proj := d ∘ projection hi gx by' ∘ c.symm
  let φ := e ∘ id ∘ c.symm
  have hc := (centers bx).modelCover.chart_smooth j
  have hd := IsManifold.subset_maximalAtlas (I := 𝓘(ℝ,H (q+1))) (n := ∞)
    ((by'.mem_atlas).mpr (by'.admitted y))
  have he := IsManifold.subset_maximalAtlas (I := 𝓘(ℝ,H (q+1+1))) (n := ∞)
    ((bx.mem_atlas).mpr (bx.admitted x))
  have hm : c x ∈ c.target := c.map_source hj
  have hi' : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    simpa only [c.left_inv hj] using (c.continuousAt_symm hm).tendsto
  have hb := open_region hi gx by'
  have hr : x ∈ {z | SerreRestriction.radius hi gx by' z < bound hi gx by'} :=
    hx.trans_lt (half_lt hi gx by')
  have hproj := (proj_smooth hi gx by').contMDiffAt (hb.mem_nhds hr)
  have hg : ∀ᶠ t in 𝓝 (c x), ContDiffAt ℝ ∞ proj t := by
    filter_upwards [c.open_target.eventually_mem hm,hi'.eventually (hb.eventually_mem hr),
      (hproj.continuousAt.tendsto.comp hi').eventually (d.open_source.eventually_mem (by'.mem y))]
      with z hz hz' h
    exact pullback_chart_smooth (τ := projection hi gx by') hc hd hz h
      ((proj_smooth hi gx by').contMDiffAt (hb.mem_nhds hz'))
  have hg' : ∀ᶠ t in 𝓝 (c x), ContDiffAt ℝ ∞ φ t := by
    filter_upwards [c.open_target.eventually_mem hm,hi'.eventually
      (e.open_source.eventually_mem (bx.mem x))] with z hz h
    exact pullback_chart_smooth (τ := id) hc he hz h contMDiffAt_id
  have hp := coordinate_germ hi gx by' (mixedSpace gy) v j y hx hj (by'.mem y)
  have hq : coordinate c (mixed bx w) =ᶠ[𝓝 (c x)]
      FormPullback.pullback φ (coordinate e (mixed bx w)) := by
    have hsec : sectionPullback (V := H (q+1+1)) id (mixed bx w) = mixed bx w := by
      funext z
      apply ContinuousAlternatingMap.ext
      intro t
      simp only [sectionPullback,ContinuousAlternatingMap.compContinuousLinearMap_apply,
        mfderiv_id]
      rfl
    have h' := coordinate_pullback_germ (τ := id) (c := c) (mixed bx w) hc he hm
      (by rw [id_eq,c.left_inv hj]; exact bx.mem x) isOpen_univ (Set.mem_univ _) contMDiffOn_id
    rw [hsec] at h'
    exact h'
  obtain ⟨u,hu₀,hu'⟩ := hu
  obtain ⟨f,hf₀,hf'⟩ := hw
  have hproj : proj (c x) = d y := by simp only [proj,Function.comp_apply,c.left_inv hj]; rfl
  have hφ : φ (c x) = e x := by simp only [φ,Function.comp_apply,c.left_inv hj,id_eq]
  refine TubeFrame.of_germs («π» := proj) (φ := φ) (u := u) (v := f)
    (c.open_target.mem_nhds hm) hg hg' hp hq.neg ?_ ?_ ?_ ?_ a ha
  · rwa [hproj]
  · rwa [hφ]
  · rw [hproj]
    exact hu'.mono fun _ h => ⟨h.1.contDiffAt.restrict_scalars ℝ,h.2⟩
  · rw [hφ]
    exact hf'.mono fun _ h => ⟨h.1.contDiffAt.restrict_scalars ℝ,h.2⟩

end Projected
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.Projected.local_frame_of_primitives
