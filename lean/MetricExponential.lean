import CartesianPatch
import MetricFaceAtlas
import DiskExponential
import MetricInterior

/-! # Disk charts and both faces on the given complex embedding -/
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
variable (by' : A.Pure (q+1)) (U : Y → Set Y) (hU : ∀ y, U y ∈ 𝓝 y)
    {t : ℝ} (hp : 0 < t) (hr : t < bound hi gx by')


theorem actualCharts (p : Y) :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    ∃ (V : Angle (i := i) gx by') (S : Set Y), IsOpen S ∧ p ∈ S ∧
      S ⊆ (by'.coord p).source ∧
      (∀ y ∈ S, ∀ z : ℂ, ContinuousAt V.e (y,z)) ∧
      ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ,H (q+1)) 𝓘(ℝ,ℂ)) 𝓘(ℝ,H (q+1+1)) ∞
        V.exponentialMap (S ×ˢ Metric.ball (0 : ℂ) (bound hi gx by')) ∧
      IsOpen (V.exponentialMap '' (S ×ˢ Metric.ball (0 : ℂ) (bound hi gx by'))) ∧
      ∀ w ∈ S ×ˢ Metric.ball (0 : ℂ) (bound hi gx by'),
        projection hi gx by' (V.exponentialMap w) = w.1 ∧
          radius hi gx by' (V.exponentialMap w) = ‖w.2‖ := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let := by'.real ∞
  let T := metricTube hi gx by'
  have hd : Module.finrank ℝ (H (q+1+1)) = Module.finrank ℝ (H (q+1)) + 2 := by
    rw [Atlas.Pure.paired_dim,Atlas.Pure.paired_dim]
    omega
  obtain ⟨V,S,ho,hp,hc,hs,he⟩ := T.exists_local_exponential ((embedded hi).real by' bx) hd p
  have h := ho.inter (by'.coord p).open_source
  exact ⟨V,_,h,⟨hp,by'.mem p⟩,Set.inter_subset_right,fun y hy => hc y hy.1,
    hs.mono (Set.prod_mono Set.inter_subset_left Set.Subset.rfl),
    V.exponentialMap_open_image T h,fun w hw => he w ⟨hw.1.1,hw.2⟩⟩

end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.actualCharts
