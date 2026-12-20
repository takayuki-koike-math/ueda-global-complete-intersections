import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The finite-order update in the Laurent formulas

Here A is the nonlinear factor in w = ξ (1 + A). Before the m-th
correction its coefficients in degrees 0 and m vanish. No convergence
is needed for the comparisons in this file.
-/

namespace KT3.Laurent
open PowerSeries
noncomputable section

/-- Coefficient of the pole of order l, used for 1 ≤ l ≤ m. -/
def principalCoeff (A : PowerSeries ℂ) (m l : ℕ) : ℂ :=
  (l : ℂ)⁻¹ * coeff (m-l) ((1+A)^l)

/-- A single summand in the formal logarithm. -/
def logTerm (A : PowerSeries ℂ) (m k : ℕ) : ℂ :=
  (-1 : ℂ)^(k+1) / (k : ℂ) * coeff m (A^k)

/-- The part of the degree-m logarithmic coefficient determined by lower degrees. -/
def known (A : PowerSeries ℂ) (m : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 2 m, logTerm A m k

/-- All terms of the logarithmic coefficient up to degree m. -/
def constantTerm (A : PowerSeries ℂ) (m : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 m, logTerm A m k

variable {A B : PowerSeries ℂ} {m l k : ℕ}

private theorem pow_diff (h : X^m ∣ A - B) (r : ℕ) : X^m ∣ A^r - B^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,pow_succ,show A^r*A - B^r*B = (A^r-B^r)*A + B^r*(A-B) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right h _)

/-- The principal part depends only on the coefficients in degrees below m. -/
theorem principalCoeff_congr (hm : 0 < m) (hl : 0 < l) (h : X^m ∣ A - B) :
    principalCoeff A m l = principalCoeff B m l := by
  have ht : X^m ∣ (1+A) - (1+B) := by simpa using h
  have he := X_pow_dvd_iff.mp (pow_diff ht l) (m-l) (by omega)
  rw [map_sub, sub_eq_zero] at he
  rw [principalCoeff,principalCoeff,he]

/-- Multiplying k ≥ 2 factors with no constant terms gains one more order. -/
theorem coeff_pow_congr (hk : 2 ≤ k) (hA : coeff 0 A = 0) (hB : coeff 0 B = 0)
    (h : X^m ∣ A - B) : coeff m (A^k) = coeff m (B^k) := by
  have hxa : X ∣ A := X_dvd_iff.mpr ((coeff_zero_eq_constantCoeff_apply A).symm.trans hA)
  have hxb : X ∣ B := X_dvd_iff.mpr ((coeff_zero_eq_constantCoeff_apply B).symm.trans hB)
  have hd : X^(m+1) ∣ A^k - B^k := by
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 2+r = (r+1)+1 by omega,pow_succ A (r+1),pow_succ B (r+1),pow_succ X m,
      show A^(r+1)*A - B^(r+1)*B =
        (A^(r+1)-B^(r+1))*A + (A-B)*B^(r+1) by ring]
    apply dvd_add
    · exact mul_dvd_mul (pow_diff h _) hxa
    · rw [pow_succ]
      exact mul_dvd_mul h (dvd_mul_of_dvd_right hxb _)
  have he := X_pow_dvd_iff.mp hd m (Nat.lt_succ_self m)
  rwa [map_sub,sub_eq_zero] at he

theorem known_congr (hA : coeff 0 A = 0) (hB : coeff 0 B = 0) (h : X^m ∣ A - B) :
    known A m = known B m := by
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [logTerm,logTerm,coeff_pow_congr (Finset.mem_Icc.mp hk).1 hA hB h]

/-- Isolate the linear term of the logarithm. -/
theorem constantTerm_eq (A : PowerSeries ℂ) (hm : 0 < m) :
    constantTerm A m = coeff m A + known A m := by
  have he : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [constantTerm,he,Finset.sum_insert (by simp)]
  simp [logTerm,known]

theorem principalCoeff_update (b : ℂ) (hm : 0 < m) (hl : 0 < l) :
    principalCoeff (A + C b * X^m) m l = principalCoeff A m l := by
  apply principalCoeff_congr hm hl
  rw [add_sub_cancel_left]
  exact dvd_mul_left _ _

theorem known_update (b : ℂ) (hm : 0 < m) (h0 : coeff 0 A = 0) :
    known (A + C b * X^m) m = known A m := by
  refine known_congr ?_ h0 ?_
  · rw [map_add,h0,coeff_C_mul,coeff_X_pow,ite_eq_right (ne_of_lt hm),mul_zero,add_zero]
  · rw [add_sub_cancel_left]
    exact dvd_mul_left _ _

/-- Adding the m-th correction affects only the linear contribution to the
logarithm. Before the correction the degree-m coefficient of A is zero. -/
theorem constantTerm_update (b : ℂ) (hm : 0 < m) (h0 : coeff 0 A = 0)
    (ht : coeff m A = 0) : constantTerm (A + C b * X^m) m = b + known A m := by
  rw [constantTerm_eq _ hm,known_update b hm h0,map_add,ht,coeff_C_mul,coeff_X_pow_self,
    zero_add,mul_one]

/-- Initial correction. The principal part is 1/w and there is no known term. -/
theorem first_order (b : ℂ) :
    principalCoeff 0 1 1 = 1 ∧ known 0 1 = 0 ∧ constantTerm (C b * X) 1 = b := by
  have h := constantTerm_update (A := 0) (m := 1) b (by decide) (map_zero _) (map_zero _)
  have hq : known 0 1 = 0 := by
    rw [known,Finset.Icc_eq_empty_of_lt (by decide : (1 : ℕ) < 2),Finset.sum_empty]
  exact ⟨by simp [principalCoeff],hq,by simpa [hq] using h⟩

/-- The two pole coefficients and the logarithmic correction in degree two. -/
theorem second_order (a b : ℂ) :
    principalCoeff (C a * X) 2 2 = 1/2 ∧
    principalCoeff (C a * X) 2 1 = a ∧
    known (C a * X) 2 = -(a^2)/2 ∧
    constantTerm (C a * X + C b * X^2) 2 = b - a^2/2 := by
  have h₀ : coeff 0 (C a * X) = 0 := by simp [coeff_C_mul,coeff_X]
  have h₂ : coeff 2 (C a * X) = 0 := by simp
  have hq : known (C a * X) 2 = -(a^2)/2 := by
    rw [known,Finset.Icc_self,Finset.sum_singleton,logTerm,mul_pow,← map_pow,
      coeff_C_mul,coeff_X_pow_self]
    norm_num
    ring
  refine ⟨?_,?_,hq,?_⟩
  · norm_num [principalCoeff,coeff_zero_eq_constantCoeff_apply]
  · norm_num [principalCoeff,coeff_C_mul,coeff_one]
  · rw [constantTerm_update b (by decide) h₀ h₂,hq]
    ring

/-- The input is indexed by the degree in the common factor, so that f n
represents the coefficient F_{n+1} of the inverse transformation. -/
def previous (f : ℕ → ℂ) (m : ℕ) : PowerSeries ℂ :=
  ∑ n ∈ Finset.Ico 1 m, C (f n) * X^n

theorem coeff_previous (f : ℕ → ℂ) (m n : ℕ) :
    coeff n (previous f m) = if 1 ≤ n ∧ n < m then f n else 0 := by
  rw [previous,map_sum]
  simp only [coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_Ico]

@[simp] theorem previous_zero (f : ℕ → ℂ) (m : ℕ) :
    coeff 0 (previous f m) = 0 := by simp [coeff_previous]

@[simp] theorem previous_top (f : ℕ → ℂ) (m : ℕ) :
    coeff m (previous f m) = 0 := by simp [coeff_previous]

theorem previous_succ (f : ℕ → ℂ) (hm : 0 < m) :
    previous f (m+1) = previous f m + C (f m) * X^m := by
  apply PowerSeries.ext
  intro n
  rw [map_add,coeff_previous,coeff_previous,coeff_C_mul,coeff_X_pow]
  by_cases hn : n = m
  · subst n
    simp [show 1 ≤ m from hm]
  · rw [ite_eq_right hn,mul_zero,add_zero]
    simp only [show n < m+1 ↔ n < m by omega]

/-- The two consecutive truncations have identical principal parts. Their
constant terms differ by precisely the newly inserted coefficient. -/
theorem step (f : ℕ → ℂ) (hm : 0 < m) :
    (∀ l, 0 < l → principalCoeff (previous f (m+1)) m l =
        principalCoeff (previous f m) m l) ∧
    constantTerm (previous f m) m = known (previous f m) m ∧
    constantTerm (previous f (m+1)) m = f m + known (previous f m) m := by
  rw [previous_succ f hm]
  refine ⟨fun _ hl => principalCoeff_update _ hm hl,?_,
    constantTerm_update _ hm (previous_zero _ _) (previous_top _ _)⟩
  rw [constantTerm_eq _ hm,previous_top,zero_add]

end
end KT3.Laurent

#print axioms KT3.Laurent.principalCoeff_update
#print axioms KT3.Laurent.known_update
#print axioms KT3.Laurent.constantTerm_eq
#print axioms KT3.Laurent.constantTerm_update
#print axioms KT3.Laurent.coeff_previous
#print axioms KT3.Laurent.step
#print axioms KT3.Laurent.first_order
#print axioms KT3.Laurent.second_order
