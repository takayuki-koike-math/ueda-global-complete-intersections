module

public import ANNS.ChapterI.NativeMetricCoordinates
public import ANNS.ChapterIII.HermitianRiemannianMetric

/-! # The underlying metric of a Hermitian manifold in normal geometry

The same real tangent metric is used in both chapters. Pulling it back
by the inverse tangent of a chart gives the real form of the Hermitian
matrix in that chart, with the normalization of III.2.107.
-/

@[expose] public section
noncomputable section
open TopologicalSpace Bundle
open scoped ContDiff Manifold Classical Bundle
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 65536

namespace ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric
open ComplexTangent NormalGeometry

variable {X : Type} [TopologicalSpace X] {AX : Atlas X} {n : ℕ}
    {bx : AX.Pure n} (gx : Metric bx)

abbrev nativeMetric :
    letI := bx.charted
    letI := bx.real ∞
    NativeMetric (H n) X := gx.riemannian

theorem nativeMetric_inner (x : X) :
    letI := bx.charted
    letI := bx.real ∞
    ∀ u v, gx.nativeMetric.inner x u v = gx.realPair x u v := by
  let := bx.charted
  let := bx.real ∞
  exact gx.atPoint_eq x

theorem nativeMetric_localForm (p : X) {z : H n} (hz : z ∈ (bx.coord p).target) :
    letI := bx.charted
    letI := bx.real ∞
    localForm gx.nativeMetric p z = realMatrix (bx.matrixIn gx.val (bx.coord p) z) := by
  let := bx.charted
  let := bx.real ∞
  ext u v
  rw [localForm,ContinuousLinearMap.bilinearComp_apply,
    inverse_eq_symmL (E := H n) p hz]
  have h := gx.coordinate_inner p _ ((bx.coord p).map_target hz) u v
  rw [(bx.coord p).right_inv hz] at h
  exact h

theorem nativeMetric_coordinate (p : X) {z : H n} (hz : z ∈ (bx.coord p).target) :
    letI := bx.charted
    letI := bx.real ∞
    (coordinateMetric gx.nativeMetric p).g z =
      realMatrix (bx.matrixIn gx.val (bx.coord p) z) :=
  gx.nativeMetric_localForm p hz

theorem nativeMetric_coordinate_apply (p : X) {z : H n} (hz : z ∈ (bx.coord p).target)
    (u v : H n) :
    letI := bx.charted
    letI := bx.real ∞
    (coordinateMetric gx.nativeMetric p).g z u v =
      2 * (OneOne.h (bx.matrixIn gx.val (bx.coord p) z) u v).re := by
  let := bx.charted
  let := bx.real ∞
  rw [gx.nativeMetric_coordinate p hz]
  exact OneOne.g_eq _ _ _

end ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric
#print axioms ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.nativeMetric_inner
#print axioms ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.nativeMetric_coordinate
#print axioms ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.nativeMetric_coordinate_apply
