import SobolevFormsFrames

/-! # A common index set for adjacent form bundles

The real-linear coordinate identification fixes the dimension even for
an empty member of the coordinate cover.
-/
open CategoryTheory TopologicalSpace Bundle Set
open ANNS ANNS.SmoothBundle ANNS.SmoothFunctions
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation FormTopology Hodge Hodge.DisplayProbe
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection ComplexTangent
open scoped Manifold ContDiff Topology

namespace KT3
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X : Type} [TopologicalSpace X] {n : ℕ}
    [ChartedSpace (Fin n → ℝ) X] {r : ℕ}
    {B : X → Type} [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    {A : Atlas X} {s : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H s) V)]

namespace SobolevFrames

variable {C : CoordinateCover (E := Fin n → ℝ) (r := r) B} {P : Presentation A V s}
    {p q : ℕ} (T : SobolevFrames C P p q)

variable (j : C.Index)

theorem chart_dimension : n = 2 * (T.chart j).dim := by
  have h := (T.realCoord j).toLinearEquiv.finrank_eq
  rw [← Module.finrank_mul_finrank ℝ ℂ (H (T.chart j).dim),Complex.finrank_real_complex] at h
  simpa [H] using h

def enumerate (a b : ℕ) : Slot (T.chart j).dim s a b ≃ Fin (Fintype.card (Slot (n/2) s a b)) :=
  Fintype.equivFinOfCardEq (by rw [show n / 2 = (T.chart j).dim by
    have := T.chart_dimension j
    omega])

end SobolevFrames
end
end KT3

#print axioms KT3.SobolevFrames.chart_dimension
#print axioms KT3.SobolevFrames.enumerate
