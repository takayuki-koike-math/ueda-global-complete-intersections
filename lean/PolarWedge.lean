import LocalCoefficient
import ResidueIntegral

/-! # Boundary orientation and the logarithmic angular term

Order the outward normal before the positive angular direction, followed
by the oriented base vectors. Expansion on the resulting boundary frame
identifies the exact expression to which the residue limit is applied.
-/
namespace KT3.Normal
open ANNS.ScalarExteriorProduct Step2Flat
open MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}

theorem left_sum (a : Form E 1) (u : Form E n) (v : Fin (n+1) → E) :
    left a u v = ∑ i : Fin (n+1), (-1 : ℂ)^i.val *
      (oneToLinear a (v i) * u (i.removeNth v)) := by
  have he := alternation_smul_one u a
  rw [← Int.cast_smul_eq_zsmul ℝ] at he
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one] at he
  rw [left_eq, ← he, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

omit [FiniteDimensional ℝ E] in
theorem mixed_scale (u : Form E n) (r : ℝ) (a : E) (h : Fin n → E) (i : Fin n) :
    u (i.succ.removeNth (Matrix.vecCons (r • a) h)) =
      r • u (i.succ.removeNth (Matrix.vecCons a h)) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    have tail (w : E) : i.succ.removeNth (Matrix.vecCons w h) =
        Matrix.vecCons w (i.removeNth h) := Fin.cons_comp_succ_succAbove w h i
    rw [tail, tail]
    let L := (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E)
      (F := ℂ) (n := m)).toContinuousLinearMap u
    change L (r • a) (i.removeNth h) = r • L a (i.removeNth h)
    rw [map_smul, ContinuousAlternatingMap.smul_apply]

/-- The mixed terms have a factor r after the angular vector is
extracted. The leading term has the negative sign from switching
the test one-form and dw. -/
theorem angular_expansion (dw : Form E 1) (u : Form E n) (w : ℂ)
    (r : ℝ) (a : E) (h : Fin n → E) :
    (-w⁻¹ • left dw u) (Matrix.vecCons (r • a) h) =
      (-oneToLinear dw (r • a) * u h +
        r • ∑ i : Fin n, oneToLinear dw (h i) *
          ((-1 : ℂ)^i.val * u (i.succ.removeNth (Matrix.vecCons a h)))) / w := by
  have hz : (0 : Fin (n+1)).removeNth (Matrix.vecCons (r • a) h) = h := rfl
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, left_sum, Fin.sum_univ_succ,
    Fin.val_zero, pow_zero, one_mul, Matrix.cons_val_zero, hz, Complex.real_smul]
  have hs :
      (∑ i : Fin n, (-1 : ℂ)^i.succ.val * (oneToLinear dw (Matrix.vecCons (r • a) h i.succ) *
        u (i.succ.removeNth (Matrix.vecCons (r • a) h)))) =
      -(r : ℂ) * ∑ i : Fin n, oneToLinear dw (h i) * ((-1 : ℂ)^i.val *
        u (i.succ.removeNth (Matrix.vecCons a h))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.cons_val_succ, Fin.val_succ, pow_succ, mixed_scale, Complex.real_smul]
    ring
  rw [hs, div_eq_mul_inv]
  ring

/-- For Ξ = dw/w ∧ γ, moving α across dw gives the sign of the residue.
The scalar λ may include the partition weights. -/
theorem swap_log (α dw : Form E 1) (γ : Form E n) (w c : ℂ) :
    c • left α (w⁻¹ • left dw γ) =
      -w⁻¹ • left dw (c • left α γ) := by
  rw [left_smul_form, left_anticomm, left_smul_form]
  ext v
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply, smul_eq_mul]
  ring

end
end KT3.Normal

#print axioms KT3.Normal.left_sum
#print axioms KT3.Normal.mixed_scale
#print axioms KT3.Normal.angular_expansion
#print axioms KT3.Normal.swap_log
