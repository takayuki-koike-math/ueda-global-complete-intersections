import MetricDisk

/-! # The metric tube admits a retraction on its whole image -/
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

def tubeDomain (by' : A.Pure (q+1)) : Opens X := by
  letI := by'.charted
  letI := bx.charted
  letI := bx.real ∞
  exact (metricTube hi gx by').N.imageTube

theorem mem_tubeDomain (by' : A.Pure (q+1)) (p : Y) : i.val.base p ∈ tubeDomain hi gx by' := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  exact (metricTube hi gx by').N.contains_image p

theorem projection_on_tube (by' : A.Pure (q+1)) :
    ContinuousOn (projection hi gx by') (tubeDomain hi gx by' : Set X) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let T := metricTube hi gx by'
  exact fun _ hx => (T.N.projection_smoothAt T.z hx).continuousAt.continuousWithinAt

end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.mem_tubeDomain
#print axioms KT3.SerreRestriction.projection_on_tube
