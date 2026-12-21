import ANNS.ChapterI.SmoothBundleCover
import ANNS.ChapterIII.DolbeaultChangeCover
import ANNS.ChapterIII.ColumnCoordinates

/-! # Bundle coordinates for smooth forms

The only compatibility condition on the vector bundle is the transition
law for its finite-dimensional fibers. The real and complex coordinates
for each display are related by a real linear change of variables. -/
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

variable {X : Type} [TopologicalSpace X] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {r : ℕ}
    {B : X → Type} [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    {A : Atlas X} {s : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H s) V)]

structure SobolevFrames (C : CoordinateCover (E := E) (r := r) B) (P : Presentation A V s)
    (p q : ℕ) where
  chart : C.Index → P.Display
  source : ∀ j x, x ∈ (C.chart j).source ↔ x ∈ (chart j).base
  realCoord : ∀ j, E ≃L[ℝ] H (chart j).dim
  read : ∀ j x, x ∈ (C.chart j).source → realCoord j (C.chart j x) = (chart j).e x
  slot : ∀ j, Slot (chart j).dim s p q ≃ Fin r
  transition : ∀ j k x, x ∈ (C.chart j).source → x ∈ (C.chart k).source → ∀ (v : B x) i,
    vector (fun l => (C.trivialization j).linearMapAt ℂ x v (slot j l)) i =
      ∑ t, (chart j).coefficient (chart k) i t x •
        Bidegree.back (Jacobian.hol ((chart j).coords (chart k)) ((chart j).e x))
          (vector (fun l => (C.trivialization k).linearMapAt ℂ x v (slot k l)) t)

namespace SobolevFrames

variable {C : CoordinateCover (E := E) (r := r) B} {P : Presentation A V s}
    {p q : ℕ} (T : SobolevFrames C P p q)

def cover : Cover P where
  I := C.Index
  count := C.countable
  chart := T.chart
  covers x := by
    obtain ⟨j,hj⟩ := C.covers x
    exact ⟨j,(T.source j x).mp hj⟩

theorem forward (j : C.Index) :
    MapsTo (T.realCoord j) (C.chart j).target (T.chart j).domain := by
  intro y hy
  have h := (C.chart j).map_target hy
  have e := T.read j _ h
  rw [(C.chart j).right_inv hy] at e
  rw [e]
  exact (T.chart j).to_domain ((T.source _ _).mp h)

theorem backward (j : C.Index) :
    MapsTo (T.realCoord j).symm (T.chart j).domain (C.chart j).target := by
  intro y hy
  have h := (T.chart j).from_domain hy
  have hx := (T.source _ _).mpr h
  have e := T.read j _ hx
  rw [(T.chart j).e.right_inv hy.1] at e
  rw [← e,ContinuousLinearEquiv.symm_apply_apply]
  exact (C.chart j).map_source hx

end SobolevFrames
end
end KT3

#print axioms KT3.SobolevFrames.cover
#print axioms KT3.SobolevFrames.forward
#print axioms KT3.SobolevFrames.backward
