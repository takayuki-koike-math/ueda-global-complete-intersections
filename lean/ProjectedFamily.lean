import ProjectedParallel
import ParallelFamily

/-! # Common parallel frames for the actual projected connection -/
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
set_option maxHeartbeats 3200000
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

section
variable {G : Type} [AddCommGroup G] [Module ℝ G]
    (f : G →ₗ[ℝ] HolOne by') (p : Y)

/-- The mixed form of a linear family of holomorphic one-forms in a fixed chart. -/
def linearMixed : G →ₗ[ℝ] H (q+1) → Form (H (q+1)) 1 := by
  let := by'.charted
  exact {
    toFun := fun v => coordinate (by'.coord p) (mixed by' (f v))
    map_add' := by
      intro v w
      rw [map_add,map_add]
      rfl
    map_smul' := by
      intro r v
      rw [map_smul,map_smul]
      rfl }

omit [ConnectedSpace Y] in
theorem mixed_potentials [T2Space Y] [FiniteDimensional ℝ G] (gy : Fundamental.Metric by')
    (hY : gy.Kahler) (z : H (q+1)) (hz : z ∈ (by'.coord p).target) :
    Nonempty (ParallelPotentials z (linearMixed f p)) := by
  let := by'.charted
  apply ParallelPotentials.simultaneous
  intro g
  obtain ⟨u,hu,hu'⟩ := mixed_primitive gy hY (f g) p z hz
  exact ⟨u,hu,hu'.mono fun _ h => ⟨h.1.contDiffAt.restrict_scalars ℝ,h.2⟩⟩

end

variable [T2Space Y] (gy : Fundamental.Metric by') (hX : gx.Kahler) (hY : gy.Kahler)
    {V : Submodule ℂ (Space gy)} (lift : V →ₗ[ℝ] HolOne bx)
    (j : NormalCover.chartIndex bx) {x : X}
    (hx : radius hi gx by' x ≤ bound hi gx by' / 2)
    (hj : letI := bx.charted
          x ∈ ((centers bx).chart j).source)

include hX hY hx hj in
/-- Work on a single open ball in an integration chart for all orthogonal
parameters, including both their projected and lifted components. -/
theorem parallel_family :
    letI := bx.charted
    let c := (centers bx).chart j
    ∃ r : ℝ, 0 < r ∧ Metric.ball (c x) r ⊆ c.target ∧
      Nonempty (ParallelFamily (Metric.ball (c x) r) (c x)
        (fun v => coordinate c (connection hi gx gy v))
        (fun w => -(coordinate c (mixed bx (lift w))))) := by
  let := by'.charted
  let := by'.real ∞
  let := bx.charted
  let := bx.real ∞
  let := KahlerOne.finite gy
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
  have hpp : proj (c x) ∈ d.target := by
    simp only [proj,Function.comp_apply,c.left_inv hj]
    exact d.map_source (by'.mem y)
  have hφ : φ (c x) ∈ e.target := by
    simp only [φ,Function.comp_apply,c.left_inv hj,id_eq]
    exact e.map_source (bx.mem x)
  obtain ⟨P⟩ := mixed_potentials ((holomorphic gy).toLinearMap.restrictScalars ℝ) y gy hY
    (proj (c x)) hpp
  obtain ⟨Q⟩ := mixed_potentials lift x gx hX (φ (c x)) hφ
  have h0 : ∀ᶠ z in 𝓝 (c x),
      z ∈ c.target ∧ (c.symm z ∈ {z | SerreRestriction.radius hi gx by' z < bound hi gx by'}) ∧
      projection hi gx by' (c.symm z) ∈ d.source ∧ c.symm z ∈ e.source ∧
      (cutoff hi gx by').χ (c.symm z) = 1 := by
    filter_upwards [c.open_target.eventually_mem hm,hi'.eventually (hb.eventually_mem hr),
      (hproj.continuousAt.tendsto.comp hi').eventually (d.open_source.eventually_mem (by'.mem y)),
      hi'.eventually (e.open_source.eventually_mem (bx.mem x)),
      hi'.eventually ((cutoff hi gx by').one _ hx)] with z hz hr hy hw h
    exact ⟨hz,hr,hy,hw,h⟩
  have h1 : ∀ᶠ z in 𝓝 (c x), ContDiffAt ℝ ∞ proj z ∧ ContDiffAt ℝ ∞ φ z := by
    filter_upwards [h0] with z hz
    exact ⟨pullback_chart_smooth (τ := projection hi gx by') hc hd hz.1 hz.2.2.1
      ((proj_smooth hi gx by').contMDiffAt (hb.mem_nhds hz.2.1)),
      pullback_chart_smooth (τ := id) hc he hz.1 hz.2.2.2.1 contMDiffAt_id⟩
  obtain ⟨r,hpos,hs⟩ := Metric.mem_nhds_iff.mp
    (h0.and (h1.and ((h1.self_of_nhds.1.continuousAt.eventually (P.ho.eventually_mem P.hx)).and
      (h1.self_of_nhds.2.continuousAt.eventually (Q.ho.eventually_mem Q.hx)))))
  refine ⟨r,hpos,fun _ hz => (hs hz).1.1,⟨ParallelFamily.of_potentials
    («π» := proj) (φ := φ) P Q Metric.isOpen_ball
    (fun _ hz => (hs hz).2.1.1.contDiffWithinAt)
    (fun _ hz => (hs hz).2.1.2.contDiffWithinAt)
    (fun _ hz => (hs hz).2.2.1) (fun _ hz => (hs hz).2.2.2) ?_ ?_⟩⟩
  · intro v z hz
    obtain ⟨hz',hr',hy,_,ho⟩ := (hs hz).1
    change (cutoff hi gx by').χ (c.symm z) •
      coordinate c (sectionPullback (projection hi gx by') (mixedSpace gy v)) z = _
    rw [ho,one_smul]
    exact coordinate_pullback_at (τ := projection hi gx by') (mixedSpace gy v) hc hd hz' hy
      ((proj_smooth hi gx by').contMDiffAt (hb.mem_nhds hr'))
  · intro w z hz
    obtain ⟨hz',_,_,he',_⟩ := (hs hz).1
    have hid : sectionPullback (V := H (q+1+1)) id (mixed bx (lift w)) = mixed bx (lift w) := by
      funext z
      apply ContinuousAlternatingMap.ext
      intro t
      simp only [sectionPullback,ContinuousAlternatingMap.compContinuousLinearMap_apply,
        mfderiv_id]
      rfl
    have h' := coordinate_pullback_at (τ := id) (c := c) (mixed bx (lift w)) hc he hz' he'
      contMDiffAt_id
    rw [hid] at h'
    exact congrArg Neg.neg h'

end Projected
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.Projected.linearMixed
#print axioms KT3.SerreRestriction.Projected.mixed_potentials
#print axioms KT3.SerreRestriction.Projected.parallel_family
