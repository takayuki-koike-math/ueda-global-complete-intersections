import Majorant
import Mathlib.Tactic.LinearCombination
import UedaTypeLinearization.MinimalStrategyCore

/-!
# A coefficientwise inequality for the quadratic majorant

Write T = d X, H = T (1 + B) and let P, Q denote the finite sums
of H^l (1 ≤ l ≤ m) and B^k (2 ≤ k ≤ m). Multiplication by 1 - (T+B)
reduces B - C P - Q to a sum with manifestly nonnegative coefficients.
We prove the inequality at every degree, then specialize to degree m.
-/

namespace KT3.Majorant
open Ueda
noncomputable section

local notation "PS" => PowerSeries ℝ
open PowerSeries (X)

private theorem nonneg_add {F G : PS} (hf : CoeffNonnegative F) (hg : CoeffNonnegative G) :
    CoeffNonnegative (F+G) := by
  intro n
  rw [map_add]
  exact add_nonneg (hf n) (hg n)

private theorem nonneg_sum_powers {F : PS} (hf : CoeffNonnegative F) (s : Finset ℕ) :
    CoeffNonnegative (∑ i ∈ s, F^i) := by
  intro n
  rw [map_sum]
  exact Finset.sum_nonneg fun i _ => coeffNonnegative_pow hf i n

/-- A nonnegative series of zero constant term can be removed from a
factor 1-S by induction on degree. No bound on the size of S is needed. -/
theorem nonneg_of_mul_one_sub {S D : PS} (hs : CoeffNonnegative S)
    (hs₀ : PowerSeries.coeff 0 S = 0) (h : CoeffNonnegative ((1-S)*D)) :
    CoeffNonnegative D := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn := h n
    rw [sub_mul,one_mul,map_sub,sub_nonneg,PowerSeries.coeff_mul] at hn
    refine le_trans (Finset.sum_nonneg ?_) hn
    intro p hp
    by_cases h₀ : p.1 = 0
    · rw [h₀,hs₀,zero_mul]
    have he := Finset.mem_antidiagonal.mp hp
    exact mul_nonneg (hs p.1) (ih p.2 (by omega))

private theorem two_sums (H : PS) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, H^k) = H * (∑ k ∈ Finset.range n, H^k) ∧
    1 + (∑ k ∈ Finset.Icc 1 n, H^k) = (∑ k ∈ Finset.range n, H^k) + H^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
      ext i
      simp only [Finset.mem_insert,Finset.mem_Icc]
      omega
    rw [he,Finset.sum_insert (by simp),Finset.sum_range_succ]
    constructor
    · rw [ih.1,pow_succ H]
      ring
    · rw [← ih.2]
      ring

private theorem principal_defect (T B : PS) (n : ℕ) :
    let H := T * (1+B)
    let P := ∑ k ∈ Finset.Icc 1 n, H^k
    T - (1-(T+B))*P =
      T * H^n + T * B^2 * (∑ k ∈ Finset.range n, H^k) := by
  intro H P
  obtain ⟨hp,hg⟩ := two_sums H n
  calc
    _ = T * (1+P) - (1-B)*P := by ring
    _ = _ := by
      unfold P
      rw [hg,hp]
      unfold H
      ring

private theorem known_defect (T B : PS) {n : ℕ} (hn : 1 ≤ n) :
    let Q := ∑ k ∈ Finset.Icc 2 n, B^k
    B^2 - (1-(T+B))*Q = B^(n+1) + T * Q := by
  intro Q
  have he : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext i
    simp only [Finset.mem_insert,Finset.mem_Icc]
    omega
  have hq : (∑ k ∈ Finset.Icc 1 n, B^k) = B+Q := by
    rw [he,Finset.sum_insert (by simp),pow_one]
  obtain ⟨hp,hg⟩ := two_sums B n
  rw [hq] at hp hg
  calc
    _ = B * (1+(B+Q)) - (B+Q) + T*Q := by ring
    _ = _ := by rw [hg,hp,pow_succ B]; ring

/-- Both finite sums taken together are dominated coefficientwise by B. -/
theorem finite_laurent_le {C : ℝ} {B T : PS} (hC : 0 ≤ C)
    (hB : CoeffNonnegative B) (hT : CoeffNonnegative T)
    (hB₀ : PowerSeries.coeff 0 B = 0) (hT₀ : PowerSeries.coeff 0 T = 0)
    (hEq : B = 2 * B^2 + T * B + PowerSeries.C C * T)
    {m : ℕ} (hm : 1 ≤ m) :
    CoeffLE (PowerSeries.C C * (∑ l ∈ Finset.Icc 1 m, (T*(1+B))^l) +
      (∑ k ∈ Finset.Icc 2 m, B^k)) B := by
  let H := T * (1+B)
  let P := ∑ l ∈ Finset.Icc 1 m, H^l
  let Q := ∑ k ∈ Finset.Icc 2 m, B^k
  let D := B - (PowerSeries.C C * P + Q)
  have hH : CoeffNonnegative H :=
    coeffNonnegative_mul hT (nonneg_add coeffNonnegative_one hB)
  have hD : CoeffNonnegative D := by
    apply nonneg_of_mul_one_sub (nonneg_add hT hB) (by rw [map_add,hT₀,hB₀,add_zero])
    have hdef : (1-(T+B))*D =
        PowerSeries.C C * (T - (1-(T+B))*P) + (B^2 - (1-(T+B))*Q) := by
      unfold D
      linear_combination hEq
    rw [hdef]
    apply nonneg_add
    · apply coeffNonnegative_C_mul hC
      unfold P H
      rw [principal_defect T B m]
      exact nonneg_add (coeffNonnegative_mul hT (coeffNonnegative_pow hH m))
        (coeffNonnegative_mul (coeffNonnegative_mul hT (coeffNonnegative_pow hB 2))
          (nonneg_sum_powers hH _))
    · unfold Q
      rw [known_defect T B hm]
      exact nonneg_add (coeffNonnegative_pow hB _)
        (coeffNonnegative_mul hT (nonneg_sum_powers hB _))
  intro n
  have e := hD n
  rw [show D = B - (PowerSeries.C C * P + Q) from rfl,map_sub,sub_nonneg] at e
  exact e

/-- Coefficient-by-coefficient form used after the circle and logarithm
estimates. The variable d stands for the reciprocal of the circle radius. -/
theorem laurent_majorant {C d : ℝ} (hC : 0 < C) (hd : 0 < d) {n : ℕ} (hn : 1 ≤ n) :
    let B : PS := PowerSeries.mk (coeff (C*d) d)
    C * (∑ l ∈ Finset.Icc 1 n, d ^ l * PowerSeries.coeff (n-l) ((1+B)^l)) +
      (∑ k ∈ Finset.Icc 2 n, PowerSeries.coeff n (B^k)) ≤ PowerSeries.coeff n B := by
  intro B
  let T : PS := PowerSeries.C d * X
  have hB : CoeffNonnegative B := by
    intro i
    rw [show B = PowerSeries.mk (coeff (C*d) d) from rfl,PowerSeries.coeff_mk]
    exact coeff_nonneg (mul_pos hC hd) hd i
  have hT : CoeffNonnegative T := coeffNonnegative_C_mul hd.le coeffNonnegative_X
  have hB₀ : PowerSeries.coeff 0 B = 0 := by simp [B]
  have hT₀ : PowerSeries.coeff 0 T = 0 := by simp [T]
  have hEq : B = 2 * B^2 + T * B + PowerSeries.C C * T := by
    have h : B = PowerSeries.C 2 * B^2 + PowerSeries.C d * (X*B) +
        PowerSeries.C (C*d) * X := formal_equation (C*d) d
    rw [map_mul,map_ofNat] at h
    simpa only [T,mul_assoc] using h
  have e := finite_laurent_le hC.le hB hT hB₀ hT₀ hEq hn n
  rw [map_add,PowerSeries.coeff_C_mul,map_sum,map_sum] at e
  refine le_trans (le_of_eq ?_) e
  refine congrArg (fun z : ℝ => C * z + _) (Finset.sum_congr rfl ?_)
  intro l hl
  unfold T
  rw [mul_pow,mul_pow,← map_pow,mul_assoc,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul',ite_eq_left (Finset.mem_Icc.mp hl).2]

end
end KT3.Majorant

#print axioms KT3.Majorant.nonneg_of_mul_one_sub
#print axioms KT3.Majorant.finite_laurent_le
#print axioms KT3.Majorant.laurent_majorant
