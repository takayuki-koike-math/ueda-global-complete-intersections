import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# The logarithmic coefficient in Lemma 4.2

All substitutions are formal. No choice of a branch of the analytic logarithm
is needed. Degree m sees only powers 1 through m because A has zero constant
term.
-/

namespace KT3.Laurent

open PowerSeries

theorem log_subst_coeff (A : PowerSeries ℂ) (hA : coeff 0 A = 0) (m : ℕ) :
    coeff m ((log ℂ).subst A) =
      ∑ k ∈ Finset.Icc 1 m, (-1 : ℂ)^(k+1) / (k : ℂ) * coeff m (A^k) := by
  rw [coeff_zero_eq_constantCoeff_apply] at hA
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hA)]
  trans ∑ k ∈ Finset.Icc 1 m, coeff k (log ℂ) • coeff m (A^k)
  · refine finsum_eq_sum_of_support_subset _ ?_
    intro k hk
    change coeff k (log ℂ) • coeff m (A^k) ≠ 0 at hk
    refine Finset.mem_Icc.mpr ⟨?_,?_⟩
    · exact Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hk)
    · by_contra! h
      have hz := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hA) k) m h
      exact hk (by rw [hz, smul_zero])
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1
    simp [coeff_log, hk0, smul_eq_mul]

/-- Write T for the reciprocal of 1+A. The factor m from the logarithmic
derivative cancels the normalization in the Laurent constant term. -/
theorem log_coeff (A T : PowerSeries ℂ) (hA : coeff 0 A = 0) (hT : (1+A)*T = 1)
    (m : ℕ) (hm : 0 < m) :
    coeff m (X * derivative A * T) =
      (m : ℂ) * ∑ k ∈ Finset.Icc 1 m, (-1 : ℂ)^(k+1) / (k : ℂ) * coeff m (A^k) := by
  have hs : HasSubst A :=
    HasSubst.of_constantCoeff_zero' ((coeff_zero_eq_constantCoeff_apply A).symm.trans hA)
  have h1 : subst A (1 : PowerSeries ℂ) = 1 := by
    rw [← coe_substAlgHom hs, map_one]
  have hi : (derivative (log ℂ)).subst A = T := by
    apply left_inv_eq_right_inv _ hT
    have h := congrArg (subst A) (derivative_log_mul_one_add_X (A := ℂ))
    rwa [subst_mul hs, subst_add hs, subst_X hs, h1] at h
  have hd : derivative ((log ℂ).subst A) = derivative A * T := by
    rw [derivative_subst hs, hi, mul_comm]
  rw [mul_assoc, ← hd, ← log_subst_coeff A hA m]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

end KT3.Laurent

#print axioms KT3.Laurent.log_subst_coeff
#print axioms KT3.Laurent.log_coeff
