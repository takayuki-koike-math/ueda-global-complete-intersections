import FrameTransition
import SobolevFormsFrames
import ANNS.ChapterI.ComplexRealBundle

/-! # The vector bundle of fixed-bidegree forms

Use the holomorphic display cover itself for the native bundle atlas.
Continuity of the transition operators is only needed on intersections.
-/
open CategoryTheory TopologicalSpace Bundle Set
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Hodge Hodge.DisplayProbe
open Bidegree Bidegree.FiberHodge Bidegree.WithFrame ComplexTangent
open scoped Classical TensorProduct

namespace KT3.FrameTransition
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X : Type} [TopologicalSpace X]
    {A : Atlas X} {s : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H s) V)]
    {P : Presentation A V s}
    {p q r : ℕ} (D : FormTopology.Cover P)
    (slot : ∀ j, Slot (D.chart j).dim s p q ≃ Fin r)
    (h : ∀ i j, ContinuousOn (changeMap (D.chart j) (D.chart i) (slot j) (slot i))
      ((D.chart i).base ∩ (D.chart j).base : Set X))

def core : VectorBundleCore ℂ X (Fin r → ℂ) D.I where
  baseSet j := (D.chart j).base
  isOpen_baseSet j := (D.chart j).base.isOpen
  indexAt x := (D.covers x).choose
  mem_baseSet_at x := (D.covers x).choose_spec
  coordChange i j := changeMap (D.chart j) (D.chart i) (slot j) (slot i)
  coordChange_self i _ hi v := changeMap_self (D.chart i) (slot i) hi v
  continuousOn_coordChange := h
  coordChange_comp i j k _ hx v :=
    changeMap_comp (D.chart k) (D.chart j) (D.chart i) (slot k) (slot j) (slot i)
      hx.2 hx.1.2 hx.1.1 v

abbrev Fiber := (core D slot h).Fiber

instance fiberNormed (x : X) : NormedAddCommGroup (Fiber D slot h x) :=
  inferInstanceAs (NormedAddCommGroup (Fin r → ℂ))

instance fiberComplex (x : X) : NormedSpace ℂ (Fiber D slot h x) :=
  inferInstanceAs (NormedSpace ℂ (Fin r → ℂ))

instance fiberReal (x : X) : NormedSpace ℝ (Fiber D slot h x) :=
  inferInstanceAs (NormedSpace ℝ (Fin r → ℂ))

instance fiberTower (x : X) : IsScalarTower ℝ ℂ (Fiber D slot h x) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (Fin r → ℂ))

instance realBundle : VectorBundle ℝ (Fin r → ℂ) (Fiber D slot h) :=
  ANNS.ComplexBundle.realVectorBundle

variable (j k : D.I) (x : X) (hj : x ∈ (D.chart j).base) (hk : x ∈ (D.chart k).base)

include hj hk in
theorem read_change (v : Fiber D slot h x) :
    ((core D slot h).localTriv j).linearMapAt ℂ x v = changeMap (D.chart j) (D.chart k) (slot j) (slot k) x
      (((core D slot h).localTriv k).linearMapAt ℂ x v) := by
  refine Eq.trans ?_ ((core D slot h).localTriv_coordChange_eq k j ⟨hk,hj⟩ _)
  have hj' : x ∈ ((core D slot h).localTriv j).baseSet := hj
  have hk' : x ∈ ((core D slot h).localTriv k).baseSet := hk
  rw [Trivialization.coordChangeL_apply (R := ℂ) _ _ ⟨hk',hj'⟩,
    ← ((core D slot h).localTriv k).symmₗ_apply (R := ℂ) hk',((core D slot h).localTriv k).symmₗ_linearMapAt hk']
  exact congrFun (((core D slot h).localTriv j).coe_linearMapAt_of_mem hj') _

include hj hk in
theorem transition (v : Fiber D slot h x) (i : Fin s) :
    vector (fun l => ((core D slot h).localTriv j).linearMapAt ℂ x v (slot j l)) i =
      ∑ t, (D.chart j).coefficient (D.chart k) i t x •
        Bidegree.back (Jacobian.hol ((D.chart j).coords (D.chart k)) ((D.chart j).e x))
          (vector (fun l => ((core D slot h).localTriv k).linearMapAt ℂ x v (slot k l)) t) := by
  rw [read_change D slot h j k x hj hk v]
  exact changeMap_vector (D.chart j) (D.chart k) (slot j) (slot k) x
    (((core D slot h).localTriv k).linearMapAt ℂ x v) i

end
end KT3.FrameTransition
#print axioms KT3.FrameTransition.core
#print axioms KT3.FrameTransition.read_change
#print axioms KT3.FrameTransition.transition
