import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Basic

/-! # Recovering vanishing coefficients from a normal order bound -/
open Polynomial Filter Asymptotics
open scoped Topology
namespace KT3.CI.K2

theorem poly_order_punctured {n : ℕ} {P : Polynomial ℂ}
    (h : (fun t => P.eval t) =O[𝓝[≠] (0 : ℂ)] (fun t => t^(n+1))) : P.coeff n = 0 := by
  have hzero (n : ℕ) (P : Polynomial ℂ)
      (h : (fun t => P.eval t) =O[𝓝[≠] (0 : ℂ)] (fun t => t^(n+1))) : P.coeff 0 = 0 := by
    have ht : Tendsto (fun t : ℂ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have h₀ : P.coeff 0 = 0 := by
      rw [coeff_zero_eq_eval_zero]
      exact tendsto_nhds_unique ((P.continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
        (h.trans_tendsto (by simpa using ht.pow (n+1)))
    exact h₀
  induction n generalizing P with
  | zero => exact hzero 0 P h
  | succ n ih =>
    have h₀ := hzero (n+1) P h
    obtain ⟨Q,rfl⟩ := X_dvd_iff.mpr h₀
    rw [coeff_X_mul]
    apply ih
    obtain ⟨C,hC⟩ := h.bound
    refine IsBigO.of_bound C ?_
    filter_upwards [hC,self_mem_nhdsWithin] with t ht hne
    rw [eval_mul,eval_X,norm_mul,pow_succ',norm_mul,mul_left_comm] at ht
    exact le_of_mul_le_mul_left ht (norm_pos_iff.mpr (show t ≠ 0 from hne))

theorem poly_order {n : ℕ} {P : Polynomial ℂ}
    (h : (fun t => P.eval t) =O[𝓝 (0 : ℂ)] (fun t => t^(n+1))) : P.coeff n = 0 :=
  poly_order_punctured (h.mono nhdsWithin_le_nhds)

end KT3.CI.K2
#print axioms KT3.CI.K2.poly_order_punctured
#print axioms KT3.CI.K2.poly_order
