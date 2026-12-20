import LaurentUpdate
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Majorizing the finite Laurent formulas

A is the local correction polynomial before the current step, and B can
be any real power series dominating its coefficients in norm. The estimates
here discard the factors 1/l and 1/k as in the proof of Corollary 1.2.
-/

namespace KT3.Laurent
open PowerSeries

variable {A : PowerSeries ℂ} {B : PowerSeries ℝ}

private theorem one_coeff_norm_le (i : ℕ) :
    ‖coeff i (1 : PowerSeries ℂ)‖ ≤ coeff i (1 : PowerSeries ℝ) := by
  simp only [coeff_one]
  split <;> simp

/-- Coefficient domination is preserved by convolution powers. -/
theorem norm_coeff_pow_le (h : ∀ i, ‖coeff i A‖ ≤ coeff i B) (k n : ℕ) :
    ‖coeff n (A^k)‖ ≤ coeff n (B^k) := by
  induction k generalizing n with
  | zero => simpa only [pow_zero] using one_coeff_norm_le n
  | succ k ih =>
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij _ => ?_)
    rw [norm_mul]
    exact mul_le_mul (ih _) (h _) (norm_nonneg _) ((norm_nonneg _).trans (ih _))

private theorem inv_nat_le_one {k : ℕ} (hk : 0 < k) : (k : ℝ)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast hk)

/-- Bound one pole coefficient before summing the principal part. -/
theorem norm_principalCoeff_le (h : ∀ i, ‖coeff i A‖ ≤ coeff i B) (m l : ℕ) (hl : 0 < l) :
    ‖principalCoeff A m l‖ ≤ coeff (m-l) ((1+B)^l) := by
  have h' (i : ℕ) : ‖coeff i (1+A)‖ ≤ coeff i (1+B) := by
    rw [map_add, map_add]
    exact (norm_add_le _ _).trans (add_le_add (one_coeff_norm_le i) (h i))
  rw [principalCoeff, norm_mul, norm_inv, Complex.norm_natCast]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_nat_le_one hl)).trans
    (norm_coeff_pow_le h' l (m-l))

/-- The part of the constant term already known at step m. -/
theorem norm_known_le (h : ∀ i, ‖coeff i A‖ ≤ coeff i B) (m : ℕ) :
    ‖known A m‖ ≤ ∑ k ∈ Finset.Icc 2 m, coeff m (B^k) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk' : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) (Finset.mem_Icc.mp hk).1
  rw [logTerm, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
    Complex.norm_natCast, one_div]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_nat_le_one hk')).trans
    (norm_coeff_pow_le h k m)

/-- On a circle of radius ρ, the reciprocal radius d = ρ⁻¹ enters to the
power l for a pole of order l. -/
theorem norm_principal_circle_le (h : ∀ i, ‖coeff i A‖ ≤ coeff i B)
    (m : ℕ) {ρ : ℝ} {w : ℂ} (hw : ‖w‖ = ρ) :
    ‖∑ l ∈ Finset.Icc 1 m, principalCoeff A m l * w⁻¹ ^ l‖ ≤
      ∑ l ∈ Finset.Icc 1 m, ρ⁻¹ ^ l * coeff (m-l) ((1+B)^l) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
  rw [norm_mul, mul_comm, norm_pow, norm_inv, hw]
  exact mul_le_mul_of_nonneg_left (norm_principalCoeff_le h m l (Finset.mem_Icc.mp hl).1)
    (pow_nonneg (inv_nonneg.mpr (hw ▸ norm_nonneg w)) l)

end KT3.Laurent

#print axioms KT3.Laurent.norm_coeff_pow_le
#print axioms KT3.Laurent.norm_principalCoeff_le
#print axioms KT3.Laurent.norm_known_le
#print axioms KT3.Laurent.norm_principal_circle_le
