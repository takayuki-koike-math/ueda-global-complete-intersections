import SobolevMatchInner
import SobolevForms
import ANNS.ChapterIII.DisplayGram

/-! # The smooth Sobolev metric and pairing from the finite Gram matrices -/
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.SmoothBundle ANNS.SmoothBundle.CoordinateCover Bundle MeasureTheory Set
open ComplexTangent HodgeVolume
open scoped ContDiff Manifold ComplexConjugate
namespace KT3.SobolevMatch
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6500
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 230000

variable {X : Type} [TopologicalSpace X] {n m r : ℕ} [ChartedSpace (Fin n → ℝ) X]
    {B : X → Type} [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    {A : Atlas X} (b : A.Pure m)

open HolBundle HolBundle.Presentation FormTopology Hodge Hodge.DisplayProbe
open Bidegree FiberHodge

variable {C b} {s : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H s) V)]
    {L : Presentation A V s} {p q : ℕ}
    (T : SobolevFrames C L p q)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j => (C.chart j).source))
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)
    (gx : Fundamental.Metric b) (h : L.Metric) (D : Cover L)
    (hΦ : ∀ j, MeasurePreserving (T.realCoord j) volume volume)

def fromFrames (b : A.Pure m) (T : SobolevFrames C L p q)
    (hΦ : ∀ j, MeasurePreserving (T.realCoord j) volume volume) :
    Realization C b where
  dim j := (T.chart j).dim
  chart j := (T.chart j).e
  hol j := (T.chart j).admitted
  sub j _ hx := (T.chart j).source ((T.source j _).mp hx)
  Φ := T.realCoord
  preserves := hΦ
  read := T.read

/-- A finite-dimensional formula with the ANNS convention for the order
of arguments. It makes no reference to global sections or integrals. -/
def FiberMetric : Prop :=
  ∀ j x, x ∈ (C.chart j).source → ∀ u v : B x,
    (g.form x).inner u v = entry gx h ⟨T.chart j,le_top⟩ ((T.chart j).e x)
      (T.value j v) (T.value j u)

theorem metric_smooth (hm : FiberMetric T g gx h) : C.SmoothHermitian g := by
  intro j a b'
  let field := fun k : Fin r => vector (fun l => (Pi.basisFun ℂ (Fin r) k) (T.slot j l))
  have hsm := (entry_smooth gx h ⟨T.chart j,le_top⟩ (field b') (field a)).comp
    (T.realCoord j).contDiff.contDiffOn (T.forward j)
  apply hsm.congr
  intro y hy
  have hx := (C.chart j).map_target hy
  have e := T.read j _ hx
  rw [(C.chart j).right_inv hy] at e
  rw [metricEntry,hm j _ hx]
  simp only [Function.comp_apply,e,SobolevFrames.value,
    (C.trivialization j).linearMapAt_symmₗ (C.source_subset _ hx)]
  rfl

theorem point_read (u : C.compatible) (j : C.Index) {x : X}
    (hx : x ∈ (C.chart j).source) :
    values (L.asMixed ⊤ p q (D.readForm p q (T.equiv D u))) ⟨T.chart j,le_top⟩
      ⟨_,(T.chart j).to_domain ((T.source _ _).mp hx)⟩ =
    T.value j (C.glue u x) := by
  funext i
  have hh := T.point_equiv D u j hx i
  rw [Form.point_eq _ _ le_top ((T.source _ _).mp hx)] at hh
  exact hh

theorem point_inner (hm : FiberMetric T g gx h) (u v : C.compatible) (x : X) :
    (g.form x).inner (C.glue u x) (C.glue v x) =
      Hodge.point gx h (L.asMixed ⊤ p q (D.readForm p q (T.equiv D v)))
        (L.asMixed ⊤ p q (D.readForm p q (T.equiv D u))) x := by
  obtain ⟨j,hj⟩ := C.covers x
  rw [hm j x hj,point_chart gx h _ _ ⟨T.chart j,le_top⟩ ((T.source _ _).mp hj),pointPair,
    point_read T D v j hj,point_read T D u j hj]
  rfl

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [T2Space X]

theorem pair (hm : FiberMetric T g gx h) (u v : C.compatible) :
    C.sobolevMetricInner P g ((fromFrames b T hΦ).density gx) u v =
      l2 gx h (L.asMixed ⊤ p q (D.readForm p q (T.equiv D v)))
        (L.asMixed ⊤ p q (D.readForm p q (T.equiv D u))) :=
  (fromFrames b T hΦ).integral P g gx u v _ (point_continuous gx h _ _)
    (point_inner T g gx h D hm u v)

end
end KT3.SobolevMatch
#print axioms KT3.SobolevMatch.fromFrames
#print axioms KT3.SobolevMatch.metric_smooth
#print axioms KT3.SobolevMatch.point_read
#print axioms KT3.SobolevMatch.point_inner
#print axioms KT3.SobolevMatch.pair
