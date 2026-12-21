import SobolevForms
import ANNS.ChapterI.BundleChartCompactValues

/-! # The local coefficient functions for all adjacent degrees -/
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

variable {a b t : ℕ} (D : Cover P) (j : C.Index)
    (σ : Slot (T.chart j).dim s a b ≃ Fin t)

def fields : D.Global a b →ₗ[ℂ] E → Fin t → ℂ where
  toFun u y l :=
    let i := σ.symm l
    (T.toReal j (restrictTo (T.chart j) a b (D.readForm a b u) i.1 i.2.1 i.2.2)).val y
  map_add' u v := by
    funext y l
    dsimp only
    rw [map_add,map_add,Pi.add_apply,Pi.add_apply,Pi.add_apply,map_add]
    rfl
  map_smul' c u := by
    funext y l
    dsimp only
    rw [map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,map_smul]
    rfl

theorem fields_smooth (u : D.Global a b) :
    ContDiffOn ℝ ∞ (T.fields D j σ u) (C.chart j).target :=
  contDiffOn_pi.mpr fun l =>
    let i := σ.symm l
    (T.toReal j (restrictTo (T.chart j) a b (D.readForm a b u) i.1 i.2.1 i.2.2)).property.1

theorem fields_apply (u : D.Global a b) {y : E} (hy : y ∈ (C.chart j).target)
    (i : Slot (T.chart j).dim s a b) :
    T.fields D j σ u y (σ i) =
    (restrictTo (T.chart j) a b (D.readForm a b u) i.1 i.2.1 i.2.2).val (T.realCoord j y) := by
  change (T.toReal j (restrictTo (T.chart j) a b (D.readForm a b u)
      (σ.symm (σ i)).1 (σ.symm (σ i)).2.1 (σ.symm (σ i)).2.2)).val _ = _
  rw [Equiv.symm_apply_apply,T.toReal_apply _ _ hy]

theorem fields_equiv (u : C.compatible) :
    T.fields D j (T.slot j) (T.equiv D u) = C.coordinateValue u j := by
  funext y l
  obtain ⟨i,rfl⟩ := (T.slot j).surjective l
  have e : restrictTo (T.chart j) p q (D.readForm p q (T.equiv D u)) =
      T.families u.val j := congrFun (T.record_assemble u) j
  change (T.toReal j (restrictTo (T.chart j) p q (D.readForm p q (T.equiv D u))
    ((T.slot j).symm (T.slot j i)).1 ((T.slot j).symm (T.slot j i)).2.1
    ((T.slot j).symm (T.slot j i)).2.2)).val _ = _
  rw [Equiv.symm_apply_apply,e]
  exact congrArg (fun f : Space (C.chart j).open_target (C.compact j) => f.val y)
    ((T.spaces j).symm_apply_apply (u.val j (T.slot j i)))

end SobolevFrames
end
end KT3

#print axioms KT3.SobolevFrames.fields_smooth
#print axioms KT3.SobolevFrames.fields_equiv
