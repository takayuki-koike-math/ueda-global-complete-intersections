import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Coefficient change of variable for a simple parameter

Use the regularized coefficient of degree n, which is the residue after
division by X^(n+1). For w = X S the logarithmic Jacobian is 1 + X S' / S.
-/
namespace KT3.Residue
open PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def jac (S : PowerSeries K) := 1 + X * derivative S * S⁻¹

omit [CharZero K] in
theorem shift (f : PowerSeries K) (n : ℕ) :
    coeff (n+1) (f * X) = coeff n f := by
  simpa only [pow_one] using coeff_mul_X_pow f 1 n

theorem euler (f : PowerSeries K) (n : ℕ) :
    coeff n (X * derivative f) = (n : K) * coeff n f := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [mul_comm, shift, coeff_derivative, Nat.cast_succ, mul_comm]

/-- Exact differentials have zero residue. -/
theorem exact_term (S : PowerSeries K) (n : ℕ) :
    coeff (n+1) ((S⁻¹)^(n+1) * jac S) = 0 := by
  have hd : X * derivative ((S⁻¹)^(n+1)) =
      -((↑(n+1 : ℕ) : PowerSeries K) *
        ((S⁻¹)^(n+1) * (X * derivative S * S⁻¹))) := by
    rw [derivative_pow,derivative_inv',Nat.add_sub_cancel,pow_succ]
    ring
  have h := euler ((S⁻¹)^(n+1)) (n+1)
  rw [hd,map_neg,coeff_natCast_mul] at h
  refine (mul_eq_zero.mp (show (↑(n+1 : ℕ) : K) *
    coeff (n+1) ((S⁻¹)^(n+1) * jac S) = 0 from ?_)).resolve_left
    (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  rw [jac,mul_add,mul_one,map_add]
  linear_combination -h

/-- A coefficient form of the formal residue change-of-variable law. -/
theorem change_variable {S : PowerSeries K} (hs : constantCoeff S ≠ 0)
    (f : PowerSeries K) (n : ℕ) :
    coeff n (f.subst (X*S) * (S⁻¹)^n * jac S) = coeff n f := by
  have hS : HasSubst (X*S) := HasSubst.of_constantCoeff_zero' (by simp)
  induction n generalizing f with
  | zero =>
    rw [pow_zero,mul_one,coeff_zero_eq_constantCoeff]
    have h0 : constantCoeff (f.subst (X*S)) = constantCoeff f :=
      constantCoeff_subst_of_constantCoeff_zero (a := X*S)
        (show constantCoeff (X*S) = 0 by simp) f
    rw [map_mul,h0]
    simp [jac]
  | succ n ih =>
    let g := mk (fun i => coeff (i+1) f)
    have he : f.subst (X*S) = g.subst (X*S) * (X*S) + C (constantCoeff f) := by
      conv => lhs; arg 2; rw [eq_shift_mul_X_add_const f]
      rw [subst_add hS,subst_mul hS,subst_X hS,subst_C]
      rfl
    have hs' := PowerSeries.mul_inv_cancel S hs
    have heq : (g.subst (X*S) * (X*S) + C (constantCoeff f)) * (S⁻¹)^(n+1) * jac S =
        (g.subst (X*S) * (S⁻¹)^n * jac S) * X +
        C (constantCoeff f) * ((S⁻¹)^(n+1) * jac S) := by
      rw [pow_succ]
      linear_combination (g.subst (X*S) * X * (S⁻¹)^n * jac S) * hs'
    rw [he,heq,map_add,shift,coeff_C_mul,exact_term,mul_zero,add_zero,ih]
    exact coeff_mk _ _

/-- The positive-exponent case gives the factor (n+l)/l in inversion. -/
theorem positive {S : PowerSeries K} (hs : constantCoeff S ≠ 0) (n l : ℕ) (hl : 0 < l) :
    (l : K) * coeff n (S^l * jac S) = ((n : K) + l) * coeff n (S^l) := by
  have hd : X * derivative (S^l) =
      (l : PowerSeries K) * (S^l * (X * derivative S * S⁻¹)) := by
    rw [derivative_pow]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
    rw [Nat.succ_sub_one,pow_succ]
    linear_combination -((↑(k+1 : ℕ) : PowerSeries K) * S^k * X * derivative S) *
      (PowerSeries.mul_inv_cancel S hs)
  have h := euler (S^l) n
  rw [hd,coeff_natCast_mul] at h
  rw [jac,mul_add,mul_one,map_add]
  linear_combination h

end
end KT3.Residue

#print axioms KT3.Residue.change_variable
#print axioms KT3.Residue.positive
