import UedaTypeLinearization.CoverConstruction.RegularSliceTaylor

/-! # Cauchy coefficients with a remainder at the required jet order

Use the transverse Taylor coefficients of the singular-curve project on
each parameter disc of a moving base point.
-/

open Asymptotics Filter Metric
open scoped Topology
namespace KT3.CI.K2

theorem drop_constant {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) :
    (fun s => f s - f 0) =O[𝓝 0] (fun s => s) := by
  simpa only [sub_zero] using h.differentiableAt.isBigO_sub

theorem taylor {R C : ℝ} {f : ℂ → ℂ} (hR : 0 < R)
    (hh : ∀ s ∈ closedBall (0 : ℂ) R, AnalyticAt ℂ f s)
    (hb : ∀ s ∈ closedBall (0 : ℂ) R, ‖f s‖ ≤ C) (n : ℕ) :
    ∃ c : ℕ → ℂ, (∀ k ∈ Finset.Icc 1 n, ‖c k‖ ≤ C * (R⁻¹)^k) ∧
    (fun s => f s - (f 0 + ∑ k ∈ Finset.Icc 1 n, c k * s^k))
      =O[𝓝 0] (fun s => s^(n+1)) := by
  refine ⟨Ueda.Transverse.coefficient f, ?_, ?_⟩
  · intro k _
    rw [inv_pow, ← div_eq_mul_inv]
    exact Ueda.Transverse.coefficient_bound hR
      (fun z hz => (hh z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => hb z (sphere_subset_closedBall hz)) k
  have h := (hh 0 (mem_closedBall_self hR.le)).hasFPowerSeriesAt.isBigO_sub_partialSum_pow (n+1)
  let P := FormalMultilinearSeries.ofScalars ℂ
    (fun k => iteratedDeriv k f 0 / k.factorial)
  have e : P.partialSum (n+1) = fun s =>
      f 0 + ∑ k ∈ Finset.Icc 1 n, Ueda.Transverse.coefficient f k * s^k := by
    funext z
    change (∑ k ∈ Finset.range (n+1), P k (fun _ => z)) = _
    have hr : Finset.range (n+1) = insert 0 (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hr, Finset.sum_insert (by simp)]
    simp only [P, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
    congr 1
    · simp
    apply Finset.sum_congr rfl
    intro k _
    rw [Ueda.Transverse.coefficient, div_eq_mul_inv]
    ring
  refine IsBigO.trans (g := fun z : ℂ => ‖z‖^(n+1)) ?_ ?_
  · change (fun y => f (0+y) - P.partialSum (n+1) y) =O[𝓝 0] (fun z => ‖z‖^(n+1)) at h
    rw [e] at h
    simpa only [zero_add] using h
  · simpa only [norm_pow] using (isBigO_refl (fun z : ℂ => z^(n+1)) (𝓝 0)).norm_left

end KT3.CI.K2
#print axioms KT3.CI.K2.taylor
#print axioms KT3.CI.K2.drop_constant
