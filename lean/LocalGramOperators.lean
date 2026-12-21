import LocalGramIntegral
import SobolevFormsOperators
import NativePairings

/-! # Chart weights for the previous, middle and following terms of the native complex -/
open CategoryTheory TopologicalSpace Bundle Set
open ANNS ANNS.SmoothBundle ANNS.SmoothFunctions
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation FormTopology Hodge Hodge.DisplayProbe
open Bidegree ComplexTangent
open scoped Manifold ContDiff

namespace KT3
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X : Type} [TopologicalSpace X] [T2Space X] {n : ℕ}
    [ChartedSpace (Fin n → ℝ) X] {r : ℕ}
    {B : X → Type} [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    {A : Atlas X} {s : ℕ} {W : HolBundle.Object A s}
    {L : Type} [AddCommGroup L] [Module ℂ L]
    {C : CoordinateCover (E := Fin n → ℝ) (r := r) B}

open CanonicalDual NativeDolbeault
open ANNS.Hodge ANNS.EllipticLocal ANNS.CoordinatePDE MeasureTheory
namespace SobolevFrames
variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {m q : ℕ} {b : A.Pure m} (T : SobolevFrames C (dualPresentation W) m (q+1))
    (D : Cover (dualPresentation W)) (g : Fundamental.Metric b) (h : (dualPresentation W).Metric)
    (hΦ : ∀ j, MeasurePreserving (T.realCoord j) volume volume)
    (j : C.Index)

include hΦ in
theorem gramStage {k t : ℕ} (σ : Slot (T.chart j).dim s m k ≃ Fin t) :
    LocalPairing j (T.gramWeight g h j σ) (stage g h D k) (T.supported D j) (T.fields D j σ) := by
  intro u hu w hw he v
  rw [stage_pair]
  exact T.gramIntegral D g h hΦ j σ u hu w hw he v

include hΦ in
theorem gramMiddle :
    LocalPairing j (T.gramWeight g h j (T.slot j)) (middle g h D q (T.equiv D))
      (fun u => T.supported D j (T.equiv D u)) (middleCoordinates C j) := by
  intro u hu w hw he v
  rw [middle_pair]
  have he' : EqOn (T.fields D j (T.slot j) (T.equiv D u)) w (C.chart j).target := by
    rw [T.fields_equiv]
    exact he
  have e := T.gramIntegral D g h hΦ j (T.slot j) (T.equiv D u) hu w hw he' (T.equiv D v)
  rw [T.fields_equiv] at e
  exact e

end SobolevFrames
end
end KT3
#print axioms KT3.SobolevFrames.gramStage
#print axioms KT3.SobolevFrames.gramMiddle
