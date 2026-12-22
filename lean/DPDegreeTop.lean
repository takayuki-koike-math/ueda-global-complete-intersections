import DPDegreeIntegral
import DPDegreePull
import ANNS.ChapterIII.CurveIntegralClass
import ANNS.ChapterIII.SerreMetricExistence

/-! # §5. The top self-intersection descends to each successive smooth cut

The degree is the ambient de Rham integral of the n-fold normalized
curvature product. Its definition makes no reference to a divisor or a flag.
The comparison holds for arbitrary smooth Hermitian metrics. -/
open CategoryTheory Set Function Filter TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open AnalyticGeometry HolBundle
open scoped Classical Topology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Degree
noncomputable section

open Bidegree Bidegree.WithFrame
open HolBundle.Presentation
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open Bidegree.WithFrame.Connection CurrentDR CurrentDR.Pairing ChernProduct

open MeasureTheory CurveIndex

variable {n : ℕ} {S T : Stage} [T2Space S.X] [CompactSpace S.X]

/-- The intrinsic top self-intersection of the given polarization, (203) of ANNS. -/
def top (b : S.A.Pure n) : ℂ := by
  let _ : MeasurableSpace S.X := borel S.X
  let _ : BorelSpace S.X := ⟨rfl⟩
  exact topNumber (Tangent.Hermitian.choose b) (fun _ => ⟨S.L,S.L.data.metric_exists.some⟩)

theorem curve [SecondCountableTopology S.X] [ConnectedSpace S.X] (b : S.A.Pure 1) :
    top (S := S) b = (algebraicDegree b (Line.cl S.L) : ℂ) := by
  let _ : MeasurableSpace S.X := borel S.X
  let _ : BorelSpace S.X := ⟨rfl⟩
  let g := Tangent.Hermitian.choose b
  let u : Factor S.A := ⟨S.L,S.L.data.metric_exists.some⟩
  change (Trace.manifold g).number (List.ofFn (fun _ : Fin 1 => u)) = _
  rw [List.ofFn_succ,List.ofFn_zero]
  exact CurveMass.trace_degree g u

variable [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology S.X]
    [SecondCountableTopology T.X] [ConnectedSpace S.X] (C : Cut S T n)

theorem metric_step [MeasurableSpace S.X] [BorelSpace S.X] [MeasurableSpace T.X] [BorelSpace T.X]
    (G : Fundamental.Metric C.small) (H : Fundamental.Metric C.large)
    (g : T.L.data.Metric) (h : S.L.data.Metric) :
    topNumber H (fun _ => ⟨T.L,g⟩) = topNumber G (fun _ => ⟨S.L,h⟩) := by
  rw [cut_integral C G H g,pull_product]
  have he := many_trace (restricted C g) (⟨S.L,h⟩ : Factor S.A) (Trace.manifold G)
    (restricted_class C g h) unit_closed n
  rw [many_product] at he
  exact he

theorem step : top (S := T) C.large = top (S := S) C.small := by
  let _ : MeasurableSpace S.X := borel S.X
  let _ : BorelSpace S.X := ⟨rfl⟩
  let _ : MeasurableSpace T.X := borel T.X
  let _ : BorelSpace T.X := ⟨rfl⟩
  exact metric_step C (Tangent.Hermitian.choose C.small) (Tangent.Hermitian.choose C.large)
    T.L.data.metric_exists.some S.L.data.metric_exists.some

end
end KT3.CI.DP.Degree

#print axioms KT3.CI.DP.Degree.top
#print axioms KT3.CI.DP.Degree.curve
#print axioms KT3.CI.DP.Degree.metric_step
#print axioms KT3.CI.DP.Degree.step
