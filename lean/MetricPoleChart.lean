import MetricPatchRead
import ResiduePatchCover

/-! # Reading normalized polar coordinates throughout the real manifold -/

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

variable {X Y : TopCat.{0}} [SecondCountableTopology X]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open LaurentFamily
variable (gy : Fundamental.Metric by') (u : HolOne bx) (a : PoleForm hi bx by')
    {P : Normal.Patch Y (q+1)} {t : ℝ}
    (U : Y → Set Y) (hU : ∀ y, U y ∈ 𝓝 y) (hp : 0 < t) (hr : t < bound hi gx by')


open ANNS.ChartTangentMaps

namespace MetricRead
variable {hi gx gy U hU hp hr}
    (R : MetricRead hi gx gy U hU hp hr P) (y : Y) (l : ℝ)
    (Q : ResidueStalks.Patch i bx by')
    (hm : sphere gx by' R.V t (y,l) ∈ Q.U)
    (ht : Q.gradient (sphere gx by' R.V t (y,l)) Q.w ≠ 0)

variable {j : R.measured.F.C.Index} {z : R.measured.F.E}
    (hz : z ∈ (R.measured.F.C.chart j).target)
    (hx : (R.measured.F.C.chart j).symm z ∈ Q.U)

/-- Away from the sphere a chart does not require a transverse vector. -/
def patchMeasured : MeasuredRead hi gx gy R.measured.charts j z := by
  letI := bx.charted
  letI := bx.real ∞
  let c := R.measured.F.C.chart j
  have hc := R.measured.F.C.modelCover.chart_smooth j
  have hd : bx.coord Q.q ∈ IsManifold.maximalAtlas 𝓘(ℝ,H (q+1+1)) ∞ X :=
    IsManifold.subset_maximalAtlas ((bx.mem_atlas).mpr (bx.admitted Q.q))
  refine ⟨Q.frames hi hx,hz,changeEquiv c (bx.coord Q.q) hc hd hz (Q.sourceX hx),?_,?_⟩
  · exact (ANNS.SmoothChartLocalLp.transition_smooth c (bx.coord Q.q) hc hd).mono
        (fun _ hy => ⟨hy.1,Q.sourceX hy.2.1⟩)
  · exact changeEquiv_eq c (bx.coord Q.q) hc hd hz (Q.sourceX hx)

omit [T2Space Y] in
theorem patchMeasured_plain : (R.patchMeasured Q hz hx).read.Plain :=
  ⟨(R.patchMeasured Q hz hx).normalized,fun x _ => Q.scalar_one x⟩

omit [T2Space Y] in
theorem measured_at (x : X) :
    ∃ j z, ∃ L : MeasuredRead hi gx gy R.measured.charts j z,
      L.read.Plain ∧ (R.measured.F.C.chart j).symm z = x := by
  obtain ⟨k,hk⟩ := R.measured.F.C.modelCover.covers x
  obtain ⟨D,hD⟩ := ResidueStalks.Patch.exists_at hi bx by' x
  let c := R.measured.F.C.chart k
  have hm : x ∈ c.source := hk
  have hn : c.symm (c x) ∈ D.U := Set.mem_of_eq_of_mem (c.left_inv hm) hD
  refine ⟨k,c x,R.patchMeasured D (j := k) (c.map_source hm) hn,?_,c.left_inv hm⟩
  exact R.patchMeasured_plain D (j := k) (c.map_source hm) hn

end MetricRead
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.MetricRead.patchMeasured
#print axioms KT3.SerreRestriction.MetricRead.measured_at
