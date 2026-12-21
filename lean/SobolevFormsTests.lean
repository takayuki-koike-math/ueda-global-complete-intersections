import SobolevFormsExtend
import TwistedAdjoints

/-! # Local tests for identifying the two twisted adjoints

For all three spaces the only input here is the coordinate expression
of the weighted integral. Smooth test extension and the agreement of
middle coordinates with the Sobolev cover follow from the frames.
-/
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
    {A : Atlas X} {s : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H s) V)]

open ANNS.Hodge ANNS.EllipticLocal ANNS.CoordinatePDE MeasureTheory
namespace SobolevFrames

variable {C : CoordinateCover (E := Fin n → ℝ) (r := r) B} {P : Presentation A V s}
    {p q : ℕ} (T : SobolevFrames C P p q)

variable {a b t : ℕ} (D : Cover P) (j : C.Index)
    (σ : Slot (T.chart j).dim s a b ≃ Fin t)

def tests (L : L2Pairing (D.Global a b)) (G : FlatLocal.Weight (C.chart j).target t)
    (integral : ∀ u, T.supported D j u → ∀ w : Chart n → Fiber t,
      System.CompactIn (C.chart j).target w → EqOn (T.fields D j σ u) w (C.chart j).target →
      ∀ x, L.pair x u = ∫ y, gramPair (G.mat y) (T.fields D j σ x y) (w y)) :
    FlatLocal.Tests L G (T.fields D j σ) where
  supported := T.supported D j
  smooth := T.fields_smooth D j σ
  extend w hw hc := T.extend D j σ w hw hc.1 hc.2
  integral := integral

def middleTests (L : L2Pairing C.compatible) (G : FlatLocal.Weight (C.chart j).target r)
    (integral : ∀ u, T.supported D j (T.equiv D u) → ∀ w : Chart n → Fiber r,
      System.CompactIn (C.chart j).target w → EqOn (C.coordinateValue u j) w (C.chart j).target →
      ∀ x, L.pair x u = ∫ y, gramPair (G.mat y) (C.coordinateValue x j y) (w y)) :
    FlatLocal.Tests L G (middleCoordinates C j) where
  supported u := T.supported D j (T.equiv D u)
  smooth u := C.coordinateValue_smooth u j
  extend w hw hc := by
    obtain ⟨v,hv,he⟩ := T.extend D j (T.slot j) w hw hc.1 hc.2
    obtain ⟨u,rfl⟩ := (T.equiv D).surjective v
    rw [T.fields_equiv] at he
    exact ⟨u,hv,he⟩
  integral := integral

end SobolevFrames
end
end KT3

#print axioms KT3.SobolevFrames.tests
#print axioms KT3.SobolevFrames.middleTests
