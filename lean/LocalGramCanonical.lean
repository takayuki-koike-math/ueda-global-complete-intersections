import SobolevFormsFrames
import ANNS.ChapterIII.PairedLebesgue
import ANNS.ChapterI.SmoothLinearChartChange
import ANNS.ChapterI.OpenCompactCover

/-! # Replacing arbitrary real coordinates by paired real and imaginary parts

The change is made on each chart target. Sources and bundle trivializations
stay fixed, so the same partition of unity and frame transition laws apply.
-/
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.SmoothBundle ANNS.SmoothBundle.CoordinateCover Bundle MeasureTheory Set
open ComplexTangent HodgeVolume
open scoped ContDiff Manifold ComplexConjugate
namespace KT3.SobolevFrames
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

open AnalyticGeometry.Integration.Restriction

private def joined (d n : ℕ) (e : d * 2 = n) :
    {Φ : (Fin n → ℝ) ≃L[ℝ] H d // MeasurePreserving Φ volume volume} := by
  cases e
  exact ⟨Atlas.Paired.join d,paired_lebesgue d⟩

theorem dim_real (j : C.Index) : (T.chart j).dim * 2 = n := by
  let e := (Atlas.Paired.join (T.chart j).dim).trans (T.realCoord j).symm
  simpa [Atlas.Paired.Model] using e.toLinearEquiv.finrank_eq

def paired (j : C.Index) : (Fin n → ℝ) ≃L[ℝ] H (T.chart j).dim :=
  (joined _ _ (T.dim_real j)).val

def standardChart (j : C.Index) : OpenPartialHomeomorph X (Fin n → ℝ) :=
  (C.chart j).transHomeomorph ((T.realCoord j).trans (T.paired j).symm).toHomeomorph

variable [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ X]

def standardCover : CoordinateCover (E := Fin n → ℝ) (r := r) B where
  Index := C.Index
  countable := C.countable
  chart := T.standardChart
  chart_smooth j := by
    obtain ⟨ha,hi⟩ := SmoothSlices.linear_chart (A := C.chart j)
      (contMDiffOn_of_mem_maximalAtlas (C.chart_smooth j))
      (contMDiffOn_symm_of_mem_maximalAtlas (C.chart_smooth j))
      ((T.realCoord j).trans (T.paired j).symm)
    exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ha hi
  trivialization := C.trivialization
  trivialization_mem := C.trivialization_mem
  source_subset := C.source_subset
  covers := C.covers
  compact j := SmoothFunctions.openCompactCover (T.standardChart j).open_target
  compact_locally j := SmoothFunctions.openCompactCover_locally (T.standardChart j).open_target

def standard : SobolevFrames T.standardCover L p q where
  chart := T.chart
  source := T.source
  realCoord := T.paired
  read j x hx := by
    change T.paired j ((T.paired j).symm (T.realCoord j (C.chart j x))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply,T.read j x hx]
  slot := T.slot
  transition := T.transition

theorem standard_preserving (j : T.standardCover.Index) :
    MeasurePreserving (T.standard.realCoord j) volume volume :=
  (joined _ _ (T.dim_real j)).property

end
end KT3.SobolevFrames
#print axioms KT3.SobolevFrames.standard
#print axioms KT3.SobolevFrames.standard_preserving
