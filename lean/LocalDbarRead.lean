import LocalDbarMatrix
import SobolevFormsLocal

/-! # The chart expression is the ANNS Dolbeault differential

Read smooth global forms in a holomorphic frame. The proof uses only
equalities on the open target, never derivatives across the chart boundary.
-/
open CategoryTheory TopologicalSpace Bundle Set
open ANNS ANNS.SmoothBundle ANNS.SmoothFunctions
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation FormTopology Hodge Hodge.DisplayProbe
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection ComplexTangent
open scoped Manifold ContDiff Topology
open Bidegree.FiberHodge ANNS.Hodge ANNS.EllipticLocal ANNS.CoordinatePDE Filter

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

variable {a b t : ℕ} (D : Cover P) (j : C.Index)
    (σ : Slot (T.chart j).dim s a b ≃ Fin t)


theorem fields_coord (u : D.Global a b) {y : Chart n} (hy : y ∈ (C.chart j).target)
    (i : Slot (T.chart j).dim s a b) :
    T.fields D j σ u y (σ i) =
      coord i (Form.point (D.readForm a b u) (T.chart j)
        ((T.chart j).e.symm (T.realCoord j y))) := by
  rw [T.fields_apply D j σ u hy]
  exact D.smoothRead_eval a b (T.chart j) i.1 (LocalDbar.entry i) u ⟨_, T.forward j hy⟩

theorem fields_vector (u : D.Global a b) {y : Chart n} (hy : y ∈ (C.chart j).target) :
    vector (T.fields D j σ u y ∘ σ) =
      Form.point (D.readForm a b u) (T.chart j) ((T.chart j).e.symm (T.realCoord j y)) := by
  refine Eq.trans ?_ (Hodge.DisplayProbe.expand
    (Form.point_degree (D.readForm a b u) (T.chart j)
      ((T.chart j).from_domain (T.forward j hy)) trivial))
  exact congrArg vector (funext (T.fields_coord D j σ u hy))

variable {l : ℕ} (τ : Slot (T.chart j).dim s a (b+1) ≃ Fin l)

theorem read_dbar (u : D.Global a b) :
    EqOn (T.fields D j τ (D.diff a b u))
      ((LocalDbar.base (T.realCoord j) σ τ).act (T.fields D j σ u)) (C.chart j).target := by
  intro y hy
  have hv := ((T.fields_smooth D j σ u).contDiffAt
    ((C.chart j).open_target.mem_nhds hy)).differentiableAt (by simp)
  funext k
  obtain ⟨i,rfl⟩ := τ.surjective k
  rw [T.fields_coord D j τ _ hy, LocalDbar.base, LocalDbar.first_act _ _ hv]
  change LocalDbar.entry i
    (Form.point (D.readForm a (b+1) (D.diff a b u)) (T.chart j)
      ((T.chart j).e.symm (T.realCoord j y)) i.1) = _
  rw [D.diff_point a b u (T.chart j) ((T.chart j).from_domain (T.forward j hy)),
    (T.chart j).e.right_inv (T.forward j hy).1]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Holomorphic.dbar_apply _ _ _ _ (T.forward j hy),Wirtinger.Db]
  let d := afterLetter (LocalDbar.entry i) .anti r
  let f := D.smoothRead a b (T.chart j) i.1 d u
  have hf := (f.property.1.contDiffAt
    ((T.chart j).domain.isOpen.mem_nhds (T.forward j hy))).differentiableAt (by simp)
  have he : ∀ᶠ z in 𝓝 y, f.val (T.realCoord j z) =
      LocalDbar.mult σ τ r (T.fields D j σ u z) (τ i) := by
    filter_upwards [(C.chart j).open_target.mem_nhds hy] with z hz
    refine (D.smoothRead_eval a b (T.chart j) i.1 d u ⟨_, T.forward j hz⟩).trans ?_
    change _ = afterLetter (LocalDbar.entry (τ.symm (τ i))) .anti r
      (vector (T.fields D j σ u z ∘ σ) (τ.symm (τ i)).1)
    rw [τ.symm_apply_apply,T.fields_vector D j σ u hz]
  have hd := LocalDbar.chart_deriv (T.realCoord j) (LocalDbar.mult σ τ r) (τ i) hv hf he
  rw [hd,hd]

end SobolevFrames
end
end KT3

#print axioms KT3.SobolevFrames.fields_coord
#print axioms KT3.SobolevFrames.fields_vector
#print axioms KT3.SobolevFrames.read_dbar
