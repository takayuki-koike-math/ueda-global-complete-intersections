import K2Compose

/-! # Finite holonomy comparison on one ray -/
namespace KT3.CI.K2
open Filter Asymptotics Polynomial
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 6600

local notation "PS" => PowerSeries ℝ
local notation "pc" => PowerSeries.coeff
variable {n : ℕ} {R M : ℝ} {A : PS} {a : ℕ → ℂ}

theorem variation {t : ℂ} {b : ℂ → ℂ} {g : ℕ → ℂ → ℂ}
    (ht : ‖t‖ = 1) (h0b : b 0 = t⁻¹) (hn : 1 ≤ n)
    (hR : 0 < R) (hm : 1 ≤ M) (h0 : pc 0 A = 0) (hnn : ∀ i, 0 ≤ pc i A)
    (ha : ∀ l, 1 ≤ l → l < n → ‖a l‖ ≤ pc l A)
    (hb : ∀ s ∈ Metric.closedBall (0 : ℂ) R, AnalyticAt ℂ b s ∧ ‖b s‖ ≤ M)
    (hg : ∀ l, ∀ s ∈ Metric.closedBall (0 : ℂ) R, AnalyticAt ℂ (g l) s)
    (hl : ∀ l, 1 ≤ l → l < n → ∀ s ∈ Metric.closedBall (0 : ℂ) R, ‖g l s‖ ≤ pc l A)
    (he : let Z := seriesPoly a n
          (fun z => b (Z.eval z) * Z.eval z -
            (seriesPoly (fun l => g l (Z.eval z)) n).eval (t⁻¹ * z)) =O[𝓝 (0 : ℂ)] (fun z => z^(n+1))) :
    ‖t^(n-1) * a n - g n 0‖ ≤ (M+1) * mass A R⁻¹ n := by
  let f := fun l s => b s * a l - (t⁻¹)^l * g l s
  have hd : discrepancy a f n =O[𝓝 0] (fun z => z^(n+1)) := by
    refine he.congr' ?_ EventuallyEq.rfl
    filter_upwards with z
    simp only [discrepancy, seriesPoly_eval, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_pow]
    unfold f
    ring
  have hest : ‖f n 0‖ ≤ (M+1) * mass A R⁻¹ n := by
    refine comparison hn ha h0 hR (by linarith) hnn ?_ ?_ hd
    · intro l _ s hs
      exact ((hb s hs).1.mul analyticAt_const).sub (analyticAt_const.mul (hg l s hs))
    intro l h1 h2 s hs
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,norm_inv,ht,inv_one,one_pow,one_mul,add_mul,one_mul]
    exact add_le_add (mul_le_mul (hb s hs).2 (ha l h1 h2) (norm_nonneg _) (by linarith))
      (hl l h1 h2 s hs)
  have hne : t ≠ 0 := norm_ne_zero_iff.mp (by rw [ht]; exact one_ne_zero)
  have ht' : t^n * t⁻¹ = t^(n-1) := by
    nth_rw 1 [← Nat.sub_add_cancel hn]
    rw [pow_succ,mul_assoc,mul_inv_cancel₀ hne,mul_one]
  have hf : t^n * f n 0 = t^(n-1) * a n - g n 0 := by
    unfold f
    rw [h0b, mul_sub, ← mul_assoc, ht', ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hne),one_mul]
  rw [← hf,norm_mul,norm_pow,ht,one_pow,one_mul]
  exact hest

end
end KT3.CI.K2
#print axioms KT3.CI.K2.variation
