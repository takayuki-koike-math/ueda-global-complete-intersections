import ExteriorPrimitive
import PolarWedge
import ANNS.ChapterIII.FrameExpansion
import ANNS.ChapterIII.PairedEvaluation
import ANNS.ChapterIII.TypedPairStar

/-! # Comparing the real alternating forms of Chapter I with the complex
exterior algebra and the normalized top coefficient of Chapter III -/
namespace KT3.SerreTube
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.Bidegree
open Bidegree.FiberHodge Positivity
open ExteriorAlgebra
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 870000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n p q k : ℕ} (L : E ≃L[ℝ] H n)

def readAlt (k : ℕ) (v : Alg n) : Form E k :=
  (Frame.realize k v).compContinuousLinearMap L.toContinuousLinearMap

omit [FiniteDimensional ℝ E] in
theorem readAlt_apply (v : Alg n) (e : Fin k → E) :
    readAlt L k v e = Frame.evaluate (L ∘ e) v :=
  Frame.realize_apply _ _

omit [FiniteDimensional ℝ E] in
theorem readAlt_paired {k : ℕ} (h : k = n * 2) (v : Alg n) :
    readAlt L k v (fun i => L.symm (Frame.paired n (finCongr h i))) / (2 : ℂ)^n =
      Bidegree.density n v := by
  subst k
  have he : (L ∘ fun i => L.symm (Frame.paired n (finCongr (rfl : n*2 = n*2) i))) =
      Frame.paired n := by
    funext i
    exact L.apply_symm_apply _
  rw [readAlt_apply, he, Frame.paired_density, mul_div_cancel_left₀ _ (pow_ne_zero _ two_ne_zero)]

private theorem typed_comm {v w : Alg n} (hv : ofType p q v) (hw : ofType 0 1 w) :
    w * v = (-1:ℂ)^(p+q) • (v*w) := by
  refine type_induction (fun t => w*t = (-1:ℂ)^(p+q) • (t*w)) ?_
    (by rw [mul_zero,zero_mul,smul_zero])
    (fun a b ha hb => by rw [mul_add,add_mul,smul_add,ha,hb])
    (fun z a ha => by rw [mul_smul_comm,smul_mul_assoc,ha,smul_comm]) hv
  intro J K
  refine type_induction (fun t => t * blade (code J K) =
      (-1:ℂ)^(p+q) • (blade (code J K) * t)) ?_
    (by rw [mul_zero,zero_mul,smul_zero])
    (fun a b ha hb => by rw [mul_add,add_mul,smul_add,ha,hb])
    (fun z a ha => by rw [mul_smul_comm,smul_mul_assoc,ha,smul_comm]) hw
  intro R S
  rw [blades_comm, cardinal, cardinal, zero_add, mul_one]

omit [FiniteDimensional ℝ E] in
theorem readAlt_one (u : Letters n) (e : E) :
    oneToLinear (readAlt L 1 (ι ℂ u)) e = Frame.evalOne (L e) u := by
  have h : ιMulti ℂ 1 (fun _ => u) = ι ℂ u := by
    rw [ιMulti_succ_apply, ιMulti_zero_apply, mul_one]
  rw [oneToLinear_apply, readAlt_apply, ← h, Frame.evaluate_det, Matrix.det_fin_one]
  rfl

theorem readAlt_prepend (v : Alg n) (u : Letters n) :
    readAlt L (k+1) (ι ℂ u * v) = left (readAlt L 1 (ι ℂ u)) (readAlt L k v) := by
  ext e
  rw [readAlt_apply, Frame.evaluate_prepend, Normal.left_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [readAlt_one, readAlt_apply, mul_assoc]
  rfl

theorem readAlt_one_form (v : Alg n) {w : Alg n} (hw : ofType p q w) (hdeg : p+q = 1) :
    readAlt L (k+1) (w*v) = left (readAlt L 1 w) (readAlt L k v) := by
  refine type_induction (fun t => readAlt L (k+1) (t*v) =
    left (readAlt L 1 t) (readAlt L k v)) ?_ ?_ ?_ ?_ hw
  · intro J K
    rcases (show (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [blade, ← monomial_basis, monomial, word_zero, one_mul, word,
        ιMulti_succ_apply, ιMulti_zero_apply, mul_one, readAlt_prepend]
    · rw [blade, ← monomial_basis, monomial, word_zero .anti, mul_one, word,
        ιMulti_succ_apply, ιMulti_zero_apply, mul_one, readAlt_prepend]
  · ext e
    rw [readAlt_apply, zero_mul, map_zero, Normal.left_sum]
    simp only [oneToLinear_apply, readAlt_apply, map_zero, zero_mul, mul_zero, Finset.sum_const_zero]
  · intro a b ha hb
    have h (d : ℕ) (u t : Alg n) : readAlt L d (u+t) = readAlt L d u + readAlt L d t := by
      ext e
      rw [ContinuousAlternatingMap.add_apply, readAlt_apply, readAlt_apply, readAlt_apply, map_add]
    rw [add_mul,h,h,left_add_one,ha,hb]
  · intro c a ha
    have h (d : ℕ) (u : Alg n) : readAlt L d (c • u) = c • readAlt L d u := by
      ext e
      rw [ContinuousAlternatingMap.smul_apply, readAlt_apply, readAlt_apply, map_smul]
    rw [smul_mul_assoc,h,h,left_smul_one,ha]

theorem readAlt_top {v w : Alg n} (hv : ofType n q v) (hw : ofType 1 0 w) :
    left (readAlt L 1 w) (readAlt L k v) = 0 := by
  rw [← readAlt_one_form L v hw rfl, excess (product_type hw hv) (by omega)]
  ext e
  rw [readAlt_apply, map_zero]
  rfl

theorem readAlt_wedge {v w : Alg n} (hv : ofType p q v) (hw : ofType 0 1 w)
    (h : k = p+q) :
    wedge (readAlt L k v) (readAlt L 1 w) = readAlt L (k+1) (v*w) := by
  subst k
  have he := readAlt_one_form (k := p+q) L v hw rfl
  rw [typed_comm hv hw, left_eq] at he
  ext e
  have ht := congrArg (fun a : Form E (p+q+1) => a e) he.symm
  simp only [ContinuousAlternatingMap.smul_apply, readAlt_apply, map_smul, Complex.real_smul,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, smul_eq_mul] at ht
  rw [readAlt_apply]
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ht

end
end KT3.SerreTube

#print axioms KT3.SerreTube.readAlt_top
#print axioms KT3.SerreTube.readAlt_wedge
#print axioms KT3.SerreTube.readAlt_paired
