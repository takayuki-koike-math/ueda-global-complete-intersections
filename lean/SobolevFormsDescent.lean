import SobolevFormsFamily

/-! # Transition laws for bundle-valued forms in Sobolev frames

A transformed family gives matching forms precisely when its original
members represent the same element of each fiber of the smooth bundle.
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

variable {X : Type} [TopologicalSpace X] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {r : ℕ}
    {B : X → Type} [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    {A : Atlas X} {s : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H s) V)]

namespace SobolevFrames

variable {C : CoordinateCover (E := E) (r := r) B} {P : Presentation A V s}
    {p q : ℕ} (T : SobolevFrames C P p q)

def value (j : C.Index) {x : X} (v : B x) :=
  vector (fun l => (C.trivialization j).linearMapAt ℂ x v (T.slot j l))

theorem value_injective (j : C.Index) {x : X} (hx : x ∈ (C.chart j).source) :
    Function.Injective (T.value j (x := x)) := by
  intro v w h
  have h' : (C.trivialization j).linearMapAt ℂ x v =
      (C.trivialization j).linearMapAt ℂ x w := by
    funext l
    obtain ⟨t,rfl⟩ := (T.slot j).surjective l
    have ht := congrArg (coord t) h
    rw [value,value,coord_vector,coord_vector] at ht
    exact ht
  have h'' := congrArg ((C.trivialization j).symmₗ ℂ x) h'
  rwa [(C.trivialization j).symmₗ_linearMapAt (C.source_subset _ hx),
    (C.trivialization j).symmₗ_linearMapAt (C.source_subset _ hx)] at h''

abbrev piece (f : C.Family) (j : C.Index) : P.Form (T.chart j).base p q :=
  T.cover.chartForm p q (T.families f) j

theorem piece_value (f : C.Family) (j : C.Index) {x : X} (hx : x ∈ (C.chart j).source)
    (i : Fin s) :
    Form.point (T.piece f j) (T.chart j) x i = T.value j (C.localValue f j x) i := by
  rw [piece,Cover.chartForm]
  change Form.point ((frameCoeffs (T.chart j) p q).symm _) _ _ _ = _
  rw [point_formula _ _ _ _ ((T.source j x).mp hx),value,CoordinateCover.localValue,
    (C.trivialization j).linearMapAt_symmₗ (C.source_subset _ hx)]
  simp only [vector,Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,
    DisplayProbe.unit,Pi.single_apply,smul_ite,smul_zero,← Finset.ite_sum_zero,
    Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun K _ => ?_
  change (T.toComplex j (f j (T.slot j (i,J,K)))).val _ • _ = _
  rw [T.toComplex_apply _ _ ((T.chart j).to_domain ((T.source j x).mp hx)),← T.read _ _ hx,
    ContinuousLinearEquiv.symm_apply_apply]

theorem piece_change (f : C.Family) (j k : C.Index) {x : X}
    (hj : x ∈ (C.chart j).source) (hk : x ∈ (C.chart k).source) (i : Fin s) :
    Form.point (T.piece f k) (T.chart j) x i = T.value j (C.localValue f k x) i := by
  have h := (T.source _ _).mp hk
  rw [Form.point_change _ _ (T.chart k) ((T.source _ _).mp hj) h h]
  simp only [T.piece_value _ k hk]
  exact (T.transition j k x hj hk (C.localValue f k x) i).symm

theorem matches_iff (f : C.Family) :
    T.cover.Matches p q (T.families f) ↔ f ∈ C.compatible := by
  constructor
  · intro h j k x
    apply T.value_injective j x.property.1
    funext i
    have hj := (T.source j x.val).mp x.property.1
    have hk := (T.source k x.val).mp x.property.2
    rw [← T.piece_value f j x.property.1,← T.piece_change f j k x.property.1 x.property.2]
    exact h j k x.val hj hk (T.chart j) hj i
  intro h j k x hj hk a ha i
  have hj' := (T.source _ _).mpr hj
  have hk' := (T.source _ _).mpr hk
  change Form.point (T.piece f j) a x i = Form.point (T.piece f k) a x i
  rw [Form.point_change _ _ (T.chart j) ha hj hj,Form.point_change (T.piece f k) _ (T.chart j) ha hj hk]
  simp only [T.piece_value f j hj',T.piece_change f j k hj' hk',h j k ⟨x,hj',hk'⟩]

end SobolevFrames
end
end KT3

#print axioms KT3.SobolevFrames.piece_value
#print axioms KT3.SobolevFrames.matches_iff
