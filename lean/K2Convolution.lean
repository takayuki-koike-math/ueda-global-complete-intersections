import K2Majorant
import AnalyticTail

/-! # One-variable coefficient comparison for the current inverse jet -/
namespace KT3.CI.K2
open Filter Asymptotics Polynomial
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 6600

local notation "PS" => PowerSeries ℝ
local notation "pc" => PowerSeries.coeff
variable {n : ℕ} {R M : ℝ} {A : PS} {a : ℕ → ℂ}

def seriesPoly (a : ℕ → ℂ) (n : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.Icc 1 n, C (a i) * X^i

theorem seriesPoly_eval (a : ℕ → ℂ) (n : ℕ) (t : ℂ) :
    (seriesPoly a n).eval t = ∑ i ∈ Finset.Icc 1 n, a i * t^i := by
  simp [seriesPoly,eval_finsetSum]

theorem seriesPoly_zero (a : ℕ → ℂ) (n : ℕ) : (seriesPoly a n).eval 0 = 0 := by
  rw [seriesPoly_eval]
  exact Finset.sum_eq_zero fun _ hi => by
    rw [zero_pow (show _ ≠ 0 from ne_of_gt (Finset.mem_Icc.mp hi).1),mul_zero]

theorem seriesPoly_coeff (a : ℕ → ℂ) (n i : ℕ) :
    (seriesPoly a n).coeff i = if i ∈ Finset.Icc 1 n then a i else 0 := by
  simp only [seriesPoly,finsetSum_coeff,coeff_C_mul_X_pow]
  simp

/-- No upper bound on the coefficient currently being solved for. -/
theorem power_lower (ha : ∀ l, 1 ≤ l → l < n → ‖a l‖ ≤ pc l A)
    (h0 : pc 0 A = 0) (k i : ℕ) (hi : i < n) :
    ‖((seriesPoly a n)^k).coeff i‖ ≤ pc i (A^k) := by
  induction k generalizing i with
  | zero =>
    simp only [pow_zero,Polynomial.coeff_one,PowerSeries.coeff_one]
    split <;> simp
  | succ k ih =>
    rw [pow_succ,pow_succ,Polynomial.coeff_mul,PowerSeries.coeff_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ij hij => ?_)
    have e := Finset.mem_antidiagonal.mp hij
    have h₁ := ih ij.1 (by omega)
    rw [norm_mul,seriesPoly_coeff]
    refine mul_le_mul h₁ ?_ (norm_nonneg _) ((norm_nonneg _).trans h₁)
    by_cases h : ij.2 = 0
    · simp [h,h0]
    rw [ite_eq_left (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)]
    exact ha _ (by omega) (by omega)

def increments (Z : Polynomial ℂ) (c : ℕ → ℂ) (n : ℕ) :=
  ∑ k ∈ Finset.Icc 1 n, C (c k) * Z^k

theorem increments_bound (ha : ∀ l, 1 ≤ l → l < n → ‖a l‖ ≤ pc l A)
    (h0 : pc 0 A = 0) {l : ℕ} (hl : l ∈ Finset.Icc 1 n) {c : ℕ → ℂ}
    (hc : ∀ k ∈ Finset.Icc 1 n, ‖c k‖ ≤ M * pc l A * R^k) :
    ‖(increments (seriesPoly a n) c n * X^l).coeff n‖ ≤
      M * (pc l A * ∑ k ∈ Finset.Icc 1 n, R^k * pc (n-l) (A^k)) := by
  obtain ⟨hl₁,hl₂⟩ := Finset.mem_Icc.mp hl
  rw [Polynomial.coeff_mul_X_pow',ite_eq_left hl₂,increments,finsetSum_coeff,
    Finset.mul_sum,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [Polynomial.coeff_C_mul,norm_mul,← mul_assoc,← mul_assoc]
  exact mul_le_mul (hc k hk) (power_lower ha h0 k _ (by omega)) (norm_nonneg _)
    ((norm_nonneg _).trans (hc k hk))

def comparePoly (a g : ℕ → ℂ) (c : ℕ → ℕ → ℂ) (n : ℕ) :=
  seriesPoly g n + ∑ l ∈ Finset.Icc 1 n, increments (seriesPoly a n) (c l) n * X^l

theorem compare_bound (ha : ∀ l, 1 ≤ l → l < n → ‖a l‖ ≤ pc l A)
    (h0 : pc 0 A = 0) (hn : 1 ≤ n) {c : ℕ → ℕ → ℂ} {g : ℕ → ℂ}
    (hc : ∀ l ∈ Finset.Icc 1 n, ∀ k ∈ Finset.Icc 1 n, ‖c l k‖ ≤ M * pc l A * R^k)
    (he : (comparePoly a g c n).coeff n = 0) : ‖g n‖ ≤ M * mass A R n := by
  rw [comparePoly,coeff_add,seriesPoly_coeff,ite_eq_left (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩),
    finsetSum_coeff,add_eq_zero_iff_eq_neg] at he
  rw [he,norm_neg,mass,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl =>
    increments_bound ha h0 hl (hc l hl))

end
end KT3.CI.K2
#print axioms KT3.CI.K2.seriesPoly_eval
#print axioms KT3.CI.K2.seriesPoly_zero
#print axioms KT3.CI.K2.seriesPoly_coeff
#print axioms KT3.CI.K2.power_lower
#print axioms KT3.CI.K2.increments_bound
#print axioms KT3.CI.K2.compare_bound
