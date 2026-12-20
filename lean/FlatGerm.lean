import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Basic

/-!
# Vanishing of an analytic germ from separate bounds at every order

The radius in the big-O hypothesis may vary with the order. Vanishing is first
proved for each homogeneous diagonal term, then on a single ball of convergence.
-/

namespace KT3
open Asymptotics Filter
open scoped Topology

/-- Cofinal vanishing orders suffice, including for normed-space-valued germs.
Neither completeness nor finite dimensionality is needed. -/
theorem flat_germ_of_cofinal_orders {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {p : E} {d : E → F} (hd : AnalyticAt 𝕜 d p)
    (h : ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ d =O[𝓝 p] (fun x => ‖x - p‖ ^ m)) :
    ∀ᶠ x in 𝓝 p, d x = 0 := by
  rcases hd with ⟨P, r, hP⟩
  have t : Tendsto (fun y : E => p + y) (𝓝 0) (𝓝 p) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (0 : E)) (𝓝 0)).const_add p
  have vanish (n : ℕ) : ∀ y : E, (P n fun _ => y) = 0 := by
    refine Nat.strong_induction_on n fun k hk => ?_
    have psum_eq : P.partialSum (k + 1) = fun y => P k fun _ => y := by
      funext z
      change (∑ i ∈ Finset.range (k + 1), P i (fun _ => z)) = _
      rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => hk i (Finset.mem_range.mp hi) z),
        zero_add]
    have herr := hP.hasFPowerSeriesAt.isBigO_sub_partialSum_pow (k + 1)
    rw [psum_eq] at herr
    obtain ⟨m, hkm, hm⟩ := h (k + 1)
    have hb : (fun y : E => d (p + y)) =O[𝓝 0] fun y => ‖y‖ ^ m := by
      simpa only [Function.comp_def, add_sub_cancel_left] using hm.comp_tendsto t
    have hb' : (fun y : E => d (p + y)) =O[𝓝 0] fun y => ‖y‖ ^ (k + 1) := by
      apply hb.trans
      apply IsBigO.of_bound 1
      filter_upwards [Metric.ball_mem_nhds (0 : E) zero_lt_one] with y hy
      simp only [Real.norm_of_nonneg (pow_nonneg (norm_nonneg y) _), one_mul]
      exact pow_le_pow_of_le_one (norm_nonneg _) (mem_ball_zero_iff.mp hy).le hkm
    have hu : (fun y : E => P k fun _ => y) =O[𝓝 0] fun y => ‖y‖ ^ (k + 1) := by
      simpa only [sub_sub_cancel] using hb'.sub herr
    exact hu.continuousMultilinearMap_apply_eq_zero
  filter_upwards [Metric.eball_mem_nhds p hP.r_pos] with z hz
  exact (hP.hasSum_sub hz).unique (hasSum_zero.congr_fun fun i => vanish i (z - p))

/-- §4.3. An analytic difference with the estimates of order `m + 2`
for each positive integer `m` vanishes on a neighborhood of the base point. -/
theorem flat_germ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : E}
    {d : E → ℂ} (hd : AnalyticAt ℂ d p)
    (h : ∀ m : ℕ, 0 < m → d =O[𝓝 p] (fun x => ‖x - p‖ ^ (m + 2))) :
    ∀ᶠ x in 𝓝 p, d x = 0 := by
  apply flat_germ_of_cofinal_orders hd
  exact fun k => ⟨k + 1 + 2, Nat.le_trans (Nat.le_succ k) (Nat.le_add_right _ _),
    h (k + 1) (Nat.succ_pos _)⟩

end KT3

#print axioms KT3.flat_germ_of_cofinal_orders
#print axioms KT3.flat_germ