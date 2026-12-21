import ANNS.ChapterIII.ColumnCoordinates
import ANNS.ChapterIII.ZeroDbarForms
import ANNS.ChapterIII.LocalWedgeRing

/-! # Smooth coefficient matrices for left exterior multiplication

Use the ANNS ordered monomials in every bidegree. Multiplying on the left
retains the sign from crossing the holomorphic factors. No nonemptiness
assumption is required for either set of slots.
-/

open TopologicalSpace ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Hodge Hodge.DisplayProbe
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection ComplexTangent Positivity
open scoped TensorProduct ContDiff Classical

namespace KT3.LocalWedge
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

variable {m r p q : ℕ} {U : Opens (H m)}

/-- Column of the left wedge operator in the frame of `Slot`s. -/
def entry (β : Local U) (i : Slot m r p (q+1)) (k : Slot m r p q) : Scalar U :=
  if i.1 = k.1 then
    readCoeff i.2.1 i.2.2 (β * ((1 : Scalar U) ⊗ₜ[ℂ] monomial k.2.1 k.2.2))
  else 0

theorem basic (β : Local U) (f : Scalar U) (w : Bidegree.Alg m)
    (I : Index p m) (J : Index (q+1) m) {z : H m} (hz : z ∈ U) :
    (readCoeff I J (β * (f ⊗ₜ[ℂ] w))).val z =
      (readCoeff I J (β * ((1 : Scalar U) ⊗ₜ[ℂ] w))).val z * f.val z := by
  rw [eval_read,eval_read,wedge_eval,wedge_eval,evaluate_basic,evaluate_basic,
    show (1 : Scalar U).val z = 1 from one_value hz,one_smul,mul_smul_comm,
    map_smul,smul_eq_mul,mul_comm]

theorem act (β : Local U) (v : Fin r → Local U)
    (hv : ∀ i, v i ∈ forms (Scalar U) m p q)
    (i : Slot m r p (q+1)) {z : H m} (hz : z ∈ U) :
    (readCoeff i.2.1 i.2.2 (β * v i.1)).val z =
      ∑ k : Slot m r p q, (entry β i k).val z * (readCoeff k.2.1 k.2.2 (v k.1)).val z := by
  let f := (evalScalar U z).comp (readCoeff i.2.1 i.2.2)
  change f (β * v i.1) = _
  conv_lhs => rw [← formula_93 (hv i.1)]
  simp only [Finset.mul_sum,map_sum,Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i.1 (s := Finset.univ) (f := fun l : Fin r =>
    ∑ I : Index p m, ∑ J : Index q m,
      (entry β i (l,I,J)).val z * (readCoeff I J (v l)).val z)]
  · refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    simp only [entry,↓reduceIte]
    exact basic β _ _ _ _ hz
  · intro l _ hl
    simp [entry,Ne.symm hl]
  · simp

end
end KT3.LocalWedge

#print axioms KT3.LocalWedge.act
