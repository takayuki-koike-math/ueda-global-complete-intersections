import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Recovering the top coefficient by transverse limits

The cap may be strictly larger than the actual order. Positive-order
holomorphic tails can be absorbed into the error in the overlap equation.
-/
namespace KT3.Leading
open Filter
open scoped Topology
noncomputable section

def eval (ν : ℕ) (c : ℕ → ℕ → ℂ) (w : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ l ∈ Finset.range (ν+1), c l n * (w n)⁻¹ ^ l

/-- Coefficients measured along a sequence in a punctured normal disc.
The ratio is the limit of the reference coordinate divided by this one. -/
structure Trace (ν : ℕ) (a : ℕ → ℂ) (t : ℂ) (z : ℕ → ℂ) where
  w : ℕ → ℂ
  c : ℕ → ℕ → ℂ
  ratio : Tendsto (fun n => z n * (w n)⁻¹) atTop (𝓝 t)
  coeff : ∀ l ≤ ν, Tendsto (c l) atTop (𝓝 (a l))

variable {ν m : ℕ} {a b : ℕ → ℂ} {t τ : ℂ} {z : ℕ → ℂ}

theorem Trace.scaled (T : Trace ν a t z) (hz : Tendsto z atTop (𝓝 0)) (hm : m ≤ ν)
    (htop : ∀ l, m < l → l ≤ ν → ∀ᶠ n in atTop, T.c l n = 0) :
    Tendsto (fun n => z n ^ m * eval ν T.c T.w n) atTop (𝓝 (t ^ m * a m)) := by
  classical
  have aux (l : ℕ) (hl : l ∈ Finset.range (ν+1)) :
      Tendsto (fun n => z n ^ m * (T.c l n * (T.w n)⁻¹ ^ l)) atTop
        (𝓝 (if l = m then t ^ m * a m else 0)) := by
    have hl' := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    by_cases h : l ≤ m
    · have hx := ((hz.pow (m-l)).mul (T.ratio.pow l)).mul (T.coeff l hl')
      have e : (0 : ℂ) ^ (m-l) * t ^ l * a l = if l = m then t ^ m * a m else 0 := by
        split
        · subst l; simp
        · rw [zero_pow (by omega : m-l ≠ 0), zero_mul, zero_mul]
      rw [e] at hx
      apply hx.congr'
      filter_upwards with n
      rw [mul_pow]
      conv_rhs => rw [← Nat.sub_add_cancel h, pow_add]
      ring
    · rw [ite_eq_right (by omega)]
      apply tendsto_const_nhds.congr'
      filter_upwards [htop l (by omega) hl'] with n hn
      simp [hn]
  have h := tendsto_finsetSum _ aux
  simpa only [eval,Finset.mul_sum,Finset.sum_ite_eq',Finset.mem_range,
    ite_eq_left (Nat.lt_succ_of_le hm)] using h

theorem compare (L : Trace ν a 1 z) (R : Trace ν b t z) (hz : Tendsto z atTop (𝓝 0))
    (hm : m ≤ ν) (hl : ∀ l, m < l → l ≤ ν → ∀ᶠ n in atTop, L.c l n = 0)
    (hr : ∀ l, m < l → l ≤ ν → ∀ᶠ n in atTop, R.c l n = 0)
    (glue : Tendsto (fun n => τ * eval ν R.c R.w n - eval ν L.c L.w n) atTop (𝓝 0)) :
    τ * t ^ m * b m = a m := by
  have ht := ((R.scaled hz hm hr).const_mul τ).sub (L.scaled hz hm hl)
  have he := (hz.pow m).mul glue
  rw [mul_zero] at he
  have eq := tendsto_nhds_unique_of_eventuallyEq ht he (by
    filter_upwards with n
    ring)
  rw [one_pow,one_mul,← mul_assoc] at eq
  exact sub_eq_zero.mp eq

end
end KT3.Leading
#print axioms KT3.Leading.Trace.scaled
#print axioms KT3.Leading.compare
