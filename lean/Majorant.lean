import ANNS.ChapterII.Siegel.GeneralMajorantConvergence
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A quadratic majorant with no small-divisor hypothesis

In §4.3 set β = C / ρ and d = 1 / ρ. The equation
`B = 2 B² + d t B + β t` is represented by its real coefficient recursion.
We normalize the linear coefficient to 1 and use only ordered compositions
of length two to compare with the existing SiegelMajorant recurrence.
-/

namespace KT3.Majorant

open SiegelMajorant

/-- The coefficient of degree n of a square with zero constant term. -/
noncomputable def squareCoeff (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 n, b i * b (n - i)

theorem squareCoeff_le (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) (n : ℕ) :
    squareCoeff b n ≤ coefficientSum b n := by
  let f : ℕ → List ℕ := fun i => [i, n - i]
  have hf : Set.InjOn f ↑(Finset.Ico 1 n) := by
    intro i _ j _ h
    exact (List.cons.inj h).1
  have hsub : (Finset.Ico 1 n).image f ⊆ coefficientPartitions n := by
    intro xs hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
    apply (coefficient_mem_partitions n _).mpr
    simp [coefficientAdmissible, f]
    omega
  calc
    _ = ∑ xs ∈ (Finset.Ico 1 n).image f, vertexProduct b xs := by
      rw [Finset.sum_image hf]
      simp [squareCoeff, f, vertexProduct]
    _ ≤ coefficientSum b n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun xs _ _ => spine_vertex_nonneg b xs (fun i _ => hb i))

/-- A normalized nonnegative sequence satisfying the quadratic inequality
has positive convergence radius. -/
theorem summable_of_quadratic_le {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (h₀ : b 0 = 0) (h₁ : b 1 = 1)
    (hrec : ∀ n, 2 ≤ n → b n ≤ a * squareCoeff b n + d * b (n - 1)) :
    ∃ r : ℝ, 0 < r ∧ Summable (fun n : ℕ => b n * r ^ n) := by
  apply general_coeff_summable (fun _ => 1) b 1 (a + d) 1
    (fun _ _ => zero_lt_one) _ (fun _ _ _ _ => by norm_num)
    zero_lt_one (add_pos ha hd) zero_lt_one h₀
    (fun n _ => hb n) h₁
  · intro n hn
    have first : b (n - 1) ≤ squareCoeff b n := by
      have h : 1 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨le_rfl, hn⟩
      simpa only [squareCoeff, h₁, one_mul] using
        (Finset.single_le_sum (f := fun i => b i * b (n - i))
          (fun i _ => mul_nonneg (hb i) (hb (n - i))) h)
    rw [one_mul]
    calc
      _ ≤ a * squareCoeff b n + d * b (n - 1) := hrec n hn
      _ ≤ (a + d) * squareCoeff b n := by
        rw [add_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left first hd.le)
      _ ≤ (a + d) * coefficientSum b n :=
        mul_le_mul_of_nonneg_left (squareCoeff_le b hb n) (add_pos ha hd).le
      _ = weightedCoefficientSum (a + d) 1 b n := by
        simp only [weightedCoefficientSum, coefficientSum, one_pow, mul_one, Finset.mul_sum]
  · intro j hj
    have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)

private noncomputable def step (β d : ℝ) (n : ℕ)
    (prev : ∀ i : ℕ, i < n → ℝ) : ℝ :=
  let c := fun i => if h : i < n then prev i h else 0
  if n = 0 then 0 else if n = 1 then β else 2 * squareCoeff c n + d * c (n - 1)

/-- Coefficients constructed by recursion, without assuming a solution. -/
noncomputable def coeff (β d : ℝ) : ℕ → ℝ :=
  Nat.lt_wfRel.wf.fix (C := fun _ => ℝ) (step β d)

private theorem coeff_step (β d : ℝ) (n : ℕ) :
    coeff β d n = step β d n (fun i _ => coeff β d i) :=
  WellFounded.fix_eq Nat.lt_wfRel.wf (step β d) n

@[simp] theorem coeff_zero (β d : ℝ) : coeff β d 0 = 0 := by
  rw [coeff_step]
  simp [step]

@[simp] theorem coeff_one (β d : ℝ) : coeff β d 1 = β := by
  rw [coeff_step]
  simp [step]

theorem coeff_rec (β d : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    coeff β d n = 2 * squareCoeff (coeff β d) n + d * coeff β d (n - 1) := by
  rw [coeff_step]
  have hn₀ : n ≠ 0 := by omega
  have hn₁ : n ≠ 1 := by omega
  have hn' : n - 1 < n := by omega
  simp only [step, hn₀, hn₁, ite_false, hn', ↓reduceDIte, squareCoeff]
  congr 2
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
  have hi' : n - i < n := by omega
  simp [hi₂, hi']

/-- The recursion gives the desired identity in the formal power series ring. -/
theorem formal_equation (β d : ℝ) :
    let B : PowerSeries ℝ := PowerSeries.mk (coeff β d)
    B = PowerSeries.C 2 * B ^ 2 + PowerSeries.C d * (PowerSeries.X * B) +
      PowerSeries.C β * PowerSeries.X := by
  intro B
  have hs (n : ℕ) : PowerSeries.coeff n (B ^ 2) = squareCoeff (coeff β d) n := by
    rw [sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
        (fun p : ℕ × ℕ => PowerSeries.coeff p.1 B * PowerSeries.coeff p.2 B) n]
    simp only [B, PowerSeries.coeff_mk, squareCoeff]
    symm
    apply Finset.sum_subset
    · intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_Ico.mp hi).2)
    · intro i hi hni
      simp only [Finset.mem_range, Finset.mem_Ico] at hi hni
      have : i = 0 ∨ i = n := by omega
      rcases this with rfl | rfl <;> simp
  have hx (n : ℕ) : PowerSeries.coeff n (PowerSeries.X * B) = coeff β d (n - 1) := by
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
        (fun p : ℕ × ℕ => PowerSeries.coeff p.1 PowerSeries.X * PowerSeries.coeff p.2 B) n]
    cases n <;> simp [B, PowerSeries.coeff_X, ite_mul]
  apply PowerSeries.ext
  intro n
  rw [map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, hs, hx, PowerSeries.coeff_X]
  simp only [B, PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · simp [hn, squareCoeff]
  by_cases h₁ : n = 1
  · simp [h₁, squareCoeff]
  rw [coeff_rec β d n (by omega)]
  simp [h₁]

theorem coeff_nonneg {β d : ℝ} (hβ : 0 < β) (hd : 0 < d) (n : ℕ) :
    0 ≤ coeff β d n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h₀ : n = 0
    · simp [h₀]
    by_cases h₁ : n = 1
    · simpa [h₁] using hβ.le
    rw [coeff_rec β d n (by omega)]
    refine add_nonneg (mul_nonneg zero_le_two ?_) (mul_nonneg hd.le (ih _ (by omega)))
    apply Finset.sum_nonneg
    intro i hi
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
    exact mul_nonneg (ih i hi₂) (ih _ (by omega))

/-- Convergence for the actual, unnormalized majorant of §4.3. -/
theorem coeff_summable {β d : ℝ} (hβ : 0 < β) (hd : 0 < d) :
    ∃ r : ℝ, 0 < r ∧ Summable (fun n : ℕ => coeff β d n * r ^ n) := by
  let b := fun n => coeff β d n / β
  have hb : ∀ n, 0 ≤ b n := fun n => div_nonneg (coeff_nonneg hβ hd n) hβ.le
  have h₀ : b 0 = 0 := by simp [b]
  have h₁ : b 1 = 1 := by simp [b, hβ.ne']
  have hrec : ∀ n, 2 ≤ n → b n ≤ 2 * β * squareCoeff b n + d * b (n - 1) := by
    intro n hn
    have hs : squareCoeff b n = squareCoeff (coeff β d) n / β ^ 2 := by
      simp only [squareCoeff, b, div_mul_div_comm, sq]
      simp only [div_eq_mul_inv, Finset.sum_mul]
    rw [hs]
    unfold b
    rw [coeff_rec β d n hn]
    exact le_of_eq (by field_simp)
  obtain ⟨r, hr, hs⟩ := summable_of_quadratic_le (mul_pos zero_lt_two hβ) hd b hb h₀ h₁ hrec
  refine ⟨r, hr, (hs.mul_left β).congr ?_⟩
  intro n
  simp only [b, ← mul_assoc, mul_div_cancel₀ _ hβ.ne']

/-- The same constants bound every coefficient, including degree zero. -/
theorem coeff_exp_bound {β d : ℝ} (hβ : 0 < β) (hd : 0 < d) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ n : ℕ, coeff β d n ≤ A * D ^ n := by
  obtain ⟨r, hr, hs⟩ := coeff_summable hβ hd
  let A := ∑' n : ℕ, coeff β d n * r ^ n
  have hA (n : ℕ) : coeff β d n * r ^ n ≤ A :=
    hs.le_tsum n (fun i _ => mul_nonneg (coeff_nonneg hβ hd i) (pow_nonneg hr.le i))
  have hpos : 0 < A := by
    apply lt_of_lt_of_le _ (hA 1)
    simpa using mul_pos hβ hr
  refine ⟨A, r⁻¹, hpos, inv_pos.mpr hr, fun n => ?_⟩
  rw [inv_pow, ← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hr n)).mpr (hA n)

end KT3.Majorant

#print axioms KT3.Majorant.summable_of_quadratic_le
#print axioms KT3.Majorant.coeff_rec
#print axioms KT3.Majorant.formal_equation
#print axioms KT3.Majorant.coeff_nonneg
#print axioms KT3.Majorant.coeff_summable
#print axioms KT3.Majorant.coeff_exp_bound
