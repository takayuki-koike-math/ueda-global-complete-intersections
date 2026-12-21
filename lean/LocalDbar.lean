import LocalDbarRead
import NativeTwist

/-! # Both arrows of the ANNS complex in Sobolev coordinates -/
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
    (j : C.Index)

local notation "A₀" => complex g h D q (T.equiv D)

theorem read_d {p : ℕ} (σ : Slot (T.chart j).dim s m q ≃ Fin p) (u : D.Global m q) :
    EqOn (C.coordinateValue ((A₀).d u) j)
      ((LocalDbar.base (T.realCoord j) σ (T.slot j)).act (T.fields D j σ u))
      (C.chart j).target := by
  rw [← T.fields_equiv D j]
  change EqOn (T.fields D j (T.slot j)
    (T.equiv D ((T.equiv D).symm (D.diff m q u)))) _ _
  rw [LinearEquiv.apply_symm_apply]
  exact T.read_dbar D j σ (T.slot j) u

theorem read_δ {t : ℕ} (τ : Slot (T.chart j).dim s m (q+1+1) ≃ Fin t) (u : C.compatible) :
    EqOn (T.fields D j τ ((A₀).δ u))
      ((LocalDbar.base (T.realCoord j) (T.slot j) τ).act (C.coordinateValue u j))
      (C.chart j).target := by
  rw [← T.fields_equiv D j]
  exact T.read_dbar D j (T.slot j) τ (T.equiv D u)

end SobolevFrames
end
end KT3
#print axioms KT3.SobolevFrames.read_d
#print axioms KT3.SobolevFrames.read_δ
