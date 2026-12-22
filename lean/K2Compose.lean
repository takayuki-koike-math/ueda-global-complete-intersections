import K2Convolution
import K2Taylor
import K2PolynomialOrder

/-! # Taylor comparison with a moving base point -/
namespace KT3.CI.K2
open Filter Asymptotics Polynomial
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 6600

local notation "PS" => PowerSeries ℝ
local notation "pc" => PowerSeries.coeff
variable {n : ℕ} {R M : ℝ} {A : PS} {a : ℕ → ℂ}

variable {f : ℕ → ℂ → ℂ}

def discrepancy (a : ℕ → ℂ) (f : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ l ∈ Finset.Icc 1 n, f l ((seriesPoly a n).eval z) * z^l

def remainder (Z : Polynomial ℂ) (f : ℂ → ℂ) (c : ℕ → ℂ) (l n : ℕ) (z : ℂ) :=
  (f (Z.eval z) - (f 0 + ∑ k ∈ Finset.Icc 1 n, c k * (Z.eval z)^k)) * z^l

theorem decompose (a : ℕ → ℂ) (f : ℕ → ℂ → ℂ) (c : ℕ → ℕ → ℂ) (n : ℕ) (t : ℂ) :
    discrepancy a f n t -
      ∑ l ∈ Finset.Icc 1 n, remainder (seriesPoly a n) (f l) (c l) l n t =
    (comparePoly a (fun i => f i 0) c n).eval t := by
  simp only [discrepancy,remainder,comparePoly,eval_add,seriesPoly_eval,eval_finsetSum,
    increments,eval_mul,eval_pow,eval_C,eval_X]
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem choose_terms {Z : Polynomial ℂ} (hz : Z.eval 0 = 0)
    (hR : 0 < R) (hM : 0 ≤ M) (hnn : ∀ i, 0 ≤ pc i A)
    (hh : ∀ l ∈ Finset.Icc 1 n, ∀ z ∈ Metric.closedBall (0 : ℂ) R, AnalyticAt ℂ (f l) z)
    (hb : ∀ l, 1 ≤ l → l < n → ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f l z‖ ≤ M * pc l A)
    (l : ℕ) (hl : l ∈ Finset.Icc 1 n) :
    ∃ c : ℕ → ℂ, (∀ k ∈ Finset.Icc 1 n, ‖c k‖ ≤ M * pc l A * (R⁻¹)^k) ∧
      remainder Z (f l) c l n =O[𝓝 0] (fun t => t^(n+1)) := by
  have hZ : AnalyticAt ℂ (fun z => Z.eval z) 0 := (KT3.Gluing.AnalyticPolynomial.const (0 : ℂ) Z).eval analyticAt_id
  have ht : Tendsto (fun z => Z.eval z) (𝓝 0) (𝓝 0) := by simpa only [hz] using hZ.continuousAt.tendsto
  have ho : (fun z => Z.eval z) =O[𝓝 (0 : ℂ)] (fun t => t) := by
    simpa only [hz,sub_zero] using drop_constant hZ
  rcases (Finset.mem_Icc.mp hl).2.eq_or_lt with rfl|hs
  · refine ⟨fun _ => 0,?_,?_⟩
    · intro k _
      rw [norm_zero]
      exact mul_nonneg (mul_nonneg hM (hnn _)) (by positivity)
    have hx := (drop_constant (hh l hl 0 (Metric.mem_closedBall_self hR.le))).comp_tendsto ht
    have hm := (hx.trans ho).mul (isBigO_refl (fun t : ℂ => t^l) (𝓝 0))
    unfold remainder
    simpa only [zero_mul,Finset.sum_const_zero,add_zero,Function.comp_def,pow_succ',
      Pi.mul_def] using hm
  obtain ⟨c,hc,he⟩ := taylor hR (hh l hl) (hb l (Finset.mem_Icc.mp hl).1 hs) n
  refine ⟨c,hc,?_⟩
  have hm := ((he.comp_tendsto ht).trans (ho.pow (n+1))).mul
    (((continuousAt_id (x := (0 : ℂ))).pow l).tendsto.isBigO_one ℂ)
  unfold remainder
  simpa only [Function.comp_def,Pi.mul_def,mul_one,Pi.pow_apply,id_eq] using hm

theorem comparison (hn : 1 ≤ n)
    (ha : ∀ l, 1 ≤ l → l < n → ‖a l‖ ≤ pc l A) (h0 : pc 0 A = 0)
    (hR : 0 < R) (hM : 0 ≤ M) (hnn : ∀ i, 0 ≤ pc i A)
    (hh : ∀ l ∈ Finset.Icc 1 n, ∀ z ∈ Metric.closedBall (0 : ℂ) R, AnalyticAt ℂ (f l) z)
    (hb : ∀ l, 1 ≤ l → l < n → ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f l z‖ ≤ M * pc l A)
    (he : discrepancy a f n =O[𝓝 0] (fun t => t^(n+1))) :
    ‖f n 0‖ ≤ M * mass A R⁻¹ n := by
  choose! c hc hg using choose_terms (seriesPoly_zero a n) hR hM hnn hh hb
  apply compare_bound (g := fun i => f i 0) ha h0 hn hc
  apply poly_order
  refine (he.sub (IsBigO.sum hg)).congr' ?_ EventuallyEq.rfl
  filter_upwards with t
  simpa only [Pi.sub_apply,Finset.sum_apply] using decompose a f c n t

end
end KT3.CI.K2
#print axioms KT3.CI.K2.decompose
#print axioms KT3.CI.K2.choose_terms
#print axioms KT3.CI.K2.comparison
