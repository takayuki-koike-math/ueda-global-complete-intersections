import LocalWedgeMatrix
import SobolevFormsOperators

/-! # The zero-order Dolbeault twist in real Sobolev coordinates

In both degrees the matrix is obtained by evaluating the scalar ANNS
wedge operator on each frame monomial and reading off its coefficients.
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

variable {X : Type} [TopologicalSpace X] {n : ℕ}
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
variable {m q p t l : ℕ} (T : SobolevFrames C (dualPresentation W) m (q+1))
    (D : Cover (dualPresentation W))

section Matrix
variable (j : C.Index) (η : AntiParameter W L)
    (σ : Slot (T.chart j).dim s m l ≃ Fin p)
    (τ : Slot (T.chart j).dim s m (l+1) ≃ Fin t)

def wedgeMatrix (a : L) (y : Chart n) (i : Fin t) (k : Fin p) : ℂ :=
  (LocalWedge.entry ((η.form a).val ⟨T.chart j,le_top⟩) (τ.symm i) (σ.symm k)).val
    (T.realCoord j y)

theorem wedgeMatrix_smooth (a : L) (i : Fin t) (k : Fin p) :
    ContDiffOn ℝ ∞ (fun y => T.wedgeMatrix j η σ τ a y i k) (C.chart j).target :=
  (LocalWedge.entry ((η.form a).val ⟨T.chart j,le_top⟩) (τ.symm i) (σ.symm k)).property.1.comp
    (T.realCoord j).contDiff.contDiffOn (T.forward j)

theorem wedge_fields (a : L) (u : D.Global m l) (v : D.Global m (l+1))
    (hv : D.readForm m (l+1) v = η.wedge m l a (D.readForm m l u))
    (y : Chart n) (hy : y ∈ (C.chart j).target) (i : Fin t) :
    T.fields D j τ v y i = ∑ k, T.wedgeMatrix j η σ τ a y i k * T.fields D j σ u y k := by
  obtain ⟨I,rfl⟩ := τ.surjective i
  rw [T.fields_apply D j τ v hy,hv,← Equiv.sum_comp σ]
  simp only [T.fields_apply D j σ u hy,wedgeMatrix,Equiv.symm_apply_apply]
  let c := T.chart j
  let f := D.readForm m l u
  exact LocalWedge.act ((η.form a).val ⟨c,le_top⟩) (f.val ⟨c,le_top⟩)
    (Form.degree f c le_top) I (T.forward j hy)

end Matrix

variable [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {b : A.Pure m} (g : Fundamental.Metric b) (h : (dualPresentation W).Metric)
    (α : AntiParameter W L) (hq : q+1+1 ≤ m)

local notation "Aτ" => flat g h D q (T.equiv D) α hq

theorem wedge_prev (prv : ∀ j, Slot (T.chart j).dim s m q ≃ Fin p)
    (a : L) (u : D.Global m q) (j : C.Index) (y : Chart n)
    (hy : y ∈ (C.chart j).target) (i : Fin r) :
    C.coordinateValue ((Aτ).w a u) j y i =
      ∑ k, T.wedgeMatrix j α (prv j) (T.slot j) a y i k * T.fields D j (prv j) u y k := by
  rw [← T.fields_equiv D j]
  exact T.wedge_fields D j α (prv j) (T.slot j) a u _
    (α.read_prev (NativeDolbeault.read g h D q (T.equiv D)) a u) y hy i

theorem wedge_next (nxt : ∀ j, Slot (T.chart j).dim s m (q+1+1) ≃ Fin t)
    (a : L) (u : C.compatible) (j : C.Index) (y : Chart n)
    (hy : y ∈ (C.chart j).target) (i : Fin t) :
    T.fields D j (nxt j) ((Aτ).v a u) y i =
      ∑ k, T.wedgeMatrix j α (T.slot j) (nxt j) a y i k * C.coordinateValue u j y k := by
  rw [← T.fields_equiv D j]
  exact T.wedge_fields D j α (T.slot j) (nxt j) a (T.equiv D u) _
    (α.read_mid (NativeDolbeault.read g h D q (T.equiv D)) a u) y hy i

end SobolevFrames
end
end KT3

#print axioms KT3.SobolevFrames.wedgeMatrix_smooth
#print axioms KT3.SobolevFrames.wedge_fields
#print axioms KT3.SobolevFrames.wedge_prev
#print axioms KT3.SobolevFrames.wedge_next
