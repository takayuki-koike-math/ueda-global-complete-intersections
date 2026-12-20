module

public import ComplexNormalEmbedding
public import DiskBoundary
public import HermitianNativeMetric
public import PurePositiveAtlas

/-! # Oriented disks and exteriors for a Hermitian embedding -/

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

namespace ANNS.ChapterIII.ComplexGeometry
open ComplexTangent AnalyticGeometry.Adjunction NormalTube NormalGeometry

variable {X Y : TopCat.{0}} [T2Space X] [CompactSpace X] [CompactSpace Y] [Nonempty Y]
    {AX : Atlas X} {A : Atlas Y} {n m : ℕ}
    {f : Y → X} (by' : A.Pure m) {bx : AX.Pure (n+1)} (gx : Fundamental.Metric bx)

def Atlas.Embedding.disk (h : A.Embedding AX f) :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    DiskTube gx.nativeMetric (H m) f := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  exact Classical.choice (DiskTube.exists_of_neighborhood
    (Classical.choice (h.normal by' bx gx.nativeMetric)) h.embedding.continuous)

theorem Atlas.Pure.paired_dim (d : ℕ) : Module.finrank ℝ (H (d+1)) = 2*d+1+1 := by
  rw [(pairedCoords d).toLinearEquiv.finrank_eq]
  simp [BoxFormStokes.Model]

end ANNS.ChapterIII.ComplexGeometry
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Embedding.disk
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.paired_dim
