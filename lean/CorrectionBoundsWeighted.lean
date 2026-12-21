import CorrectionBoundsStart

/-! # The weighted Laurent recurrence before discarding the denominators

The radius in the principal part occurs only in powers of its reciprocal.
All coefficients used to form the polynomial A_{m−1} are of lower order. -/
namespace KT3.Laurent
open Filter
open scoped Topology
noncomputable section
variable {J : Type} {f : J → ℕ → ℂ} {C ρ : ℝ}

open PowerSeries

def sizePolynomial (f : J → ℕ → ℂ) (m : ℕ) : PowerSeries ℝ :=
  ∑ n ∈ Finset.Ico 1 m, PowerSeries.C (correctionSize f n) * PowerSeries.X^n

theorem sizePolynomial_coeff (f : J → ℕ → ℂ) (m n : ℕ) :
    coeff n (sizePolynomial f m) = if 1 ≤ n ∧ n < m then correctionSize f n else 0 := by
  rw [sizePolynomial,map_sum]
  simp only [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_Ico]

def poleEstimate (f : J → ℕ → ℂ) (ρ : ℝ) (m : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 m, ρ⁻¹ ^ l / (l : ℝ) * coeff (m-l) ((1 + sizePolynomial f m)^l)

def logEstimate (f : J → ℕ → ℂ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 m, coeff m ((sizePolynomial f m)^k) / (k : ℝ)

namespace UniformEstimate

theorem previous_le (h : UniformEstimate f C ρ) (hC : 0 < C) (hρ : 0 < ρ)
    (m : ℕ) (j : J) (n : ℕ) :
    ‖coeff n (previous (f j) m)‖ ≤ coeff n (sizePolynomial f m) := by
  rw [coeff_previous,sizePolynomial_coeff]
  split
  · next he => exact h.le_size hC hρ n he.1 j
  · exact (norm_zero (E := ℂ)).le

theorem principal_weighted (h : UniformEstimate f C ρ) (hC : 0 < C) (hρ : 0 < ρ)
    (m : ℕ) (j : J) (w : ℂ) (hw : ‖w‖ = ρ) :
    ‖principalValue (previous (f j) m) m w‖ ≤ poleEstimate f ρ m := by
  have hs (n : ℕ) :
      ‖coeff n (1 + previous (f j) m)‖ ≤ coeff n (1 + sizePolynomial f m) := by
    rw [map_add,map_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ (h.previous_le hC hρ m j n))
    simp only [coeff_one]
    split <;> simp
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [principalCoeff,norm_mul,norm_mul,norm_inv,Complex.norm_natCast,norm_pow,norm_inv,hw,
    mul_comm _ (ρ⁻¹ ^ l),← mul_assoc,← div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (norm_coeff_pow_le hs l _) (by positivity)

theorem known_weighted (h : UniformEstimate f C ρ) (hC : 0 < C) (hρ : 0 < ρ)
    (m : ℕ) (j : J) :
    ‖known (previous (f j) m) m‖ ≤ logEstimate f m := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [logTerm,norm_mul,norm_div,norm_pow,norm_neg,norm_one,one_pow,Complex.norm_natCast,
    one_div,mul_comm,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (norm_coeff_pow_le (h.previous_le hC hρ m j) k _) (by positivity)

theorem size_recurrence [Nonempty J] (h : UniformEstimate f C ρ) (hC : 0 < C) (hρ : 0 < ρ)
    (m : ℕ) (hm : 1 ≤ m) :
    correctionSize f m ≤ C * poleEstimate f ρ m + logEstimate f m := by
  have hp := h.principal_weighted hC hρ m
  have hn : 0 ≤ poleEstimate f ρ m := (norm_nonneg _).trans
    (hp (Classical.arbitrary J) ρ (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]))
  apply correctionSize_le
  intro j
  let q := known (previous (f j) m) m
  exact (show ‖f j m‖ = ‖f j m + q - q‖ by rw [add_sub_cancel_right]).le.trans
    ((norm_sub_le _ _).trans (add_le_add (h m hm _ hn hp j) (h.known_weighted hC hρ m j)))

end UniformEstimate

end
end KT3.Laurent
#print axioms KT3.Laurent.sizePolynomial_coeff
#print axioms KT3.Laurent.UniformEstimate.previous_le
#print axioms KT3.Laurent.UniformEstimate.principal_weighted
#print axioms KT3.Laurent.UniformEstimate.known_weighted
#print axioms KT3.Laurent.UniformEstimate.size_recurrence
