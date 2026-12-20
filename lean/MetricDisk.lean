import HermitianDisk
import PatchProjection
import GeometricTubes
import FixedTube

/-! # The embedded divisor, its metric tube and the actual projection -/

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

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y] in
include hi in
theorem embedded : A.Embedding AX i.val.base :=
  ⟨ResidueStalks.immersion hi, hi.closed.toIsEmbedding⟩

def metricTube (by' : A.Pure (q+1)) :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    DiskTube (Y := Y) (M := X) gx.nativeMetric (H (q+1)) (i.val.base : Y → X) :=
  (embedded hi).disk by' gx

def projection (by' : A.Pure (q+1)) : X → Y := by
  letI := by'.charted
  letI := bx.charted
  letI := bx.real ∞
  let T := metricTube hi gx by'
  exact T.N.projection T.z

theorem projection_smooth (by' : A.Pure (q+1)) (y : Y) :
    letI := bx.charted
    letI := by'.charted
    ContMDiffAt 𝓘(ℝ, H (q+1+1)) 𝓘(ℝ, H (q+1)) ∞ (projection hi gx by') (show X from i.val.base y) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let T := metricTube hi gx by'
  exact T.N.projection_smoothAt T.z (T.N.contains_image y)

theorem projection_image (by' : A.Pure (q+1)) (y : Y) :
    projection hi gx by' (i.val.base y) = y := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let T := metricTube hi gx by'
  exact T.N.projection_image T.z y

end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.metricTube
#print axioms KT3.SerreRestriction.projection_smooth
#print axioms KT3.SerreRestriction.projection_image
