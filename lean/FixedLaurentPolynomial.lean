import LaurentDivideNormal

/-! # The polynomial obtained by clearing a finite Laurent principal part

Recover the input coefficients by repeated analytic division on a transverse
line. Only equality of the germs on the punctured line is needed. -/
open Filter
open scoped Topology
noncomputable section
namespace KT3.LaurentDivide

def cleared (a : ℕ → ℂ) : ℕ → ℂ → ℂ
  | 0, _ => a 0
  | m+1, w => a (m+1) + w * cleared a m w

theorem cleared_zero (a : ℕ → ℂ) (m : ℕ) : cleared a m 0 = a m := by
  cases m <;> simp [cleared]

theorem continuous_cleared (a : ℕ → ℂ) (m : ℕ) : Continuous (cleared a m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    exact continuous_const.add (continuous_id.mul ih)

theorem clear_value (a : ℕ → ℂ) (m : ℕ) {w : ℂ} (hw : w ≠ 0) :
    cleared a m w = w ^ m * ∑ l ∈ Finset.range (m+1), a l * w⁻¹ ^ l := by
  induction m with
  | zero => simp [cleared]
  | succ m ih =>
    rw [Finset.sum_range_succ,mul_add,inv_pow,cleared,ih,
      mul_left_comm (w ^ (m+1)) (a (m+1)),mul_inv_cancel₀ (pow_ne_zero _ hw),mul_one,
      pow_succ']
    ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E × ℂ → ℂ} {p : E} {a : ℕ → ℂ} {m : ℕ}

omit [FiniteDimensional ℂ E] in
/-- Evaluation at the axis reads the highest pole term. -/
theorem axis_cleared (hf : AnalyticAt ℂ f (p,0))
    (he : ∀ᶠ w in 𝓝[≠] (0 : ℂ), f (p,w) = cleared a m w) : f (p,0) = a m := by
  have hc : ContinuousAt (fun w => f (p,w)) 0 :=
    hf.continuousAt.comp (continuousAt_const.prodMk_nhds continuousAt_id)
  rw [← cleared_zero a m]
  exact tendsto_nhds_unique_of_eventuallyEq (hc.tendsto.mono_left nhdsWithin_le_nhds)
    ((continuous_cleared a m).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) he

theorem recover_cleared (hf : AnalyticAt ℂ f (p,0))
    (he : ∀ᶠ w in 𝓝[≠] (0 : ℂ), f (p,w) = cleared a m w)
    {l : ℕ} (hl : l ≤ m) : coeff m f l p = a l := by
  induction m generalizing f with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hl
    simpa only [coeff,Nat.sub_self,Function.iterate_zero_apply] using axis_cleared hf he
  | succ m ih =>
    rcases eq_or_lt_of_le hl with h|h
    · subst l
      simpa only [coeff,Nat.sub_self,Function.iterate_zero_apply] using axis_cleared hf he
    have hle := Nat.le_of_lt_succ h
    rw [coeff,Nat.succ_sub hle,Function.iterate_succ_apply]
    apply ih (analytic_shift hf) _ hle
    have hz := axis_cleared hf he
    filter_upwards [he,self_mem_nhdsWithin] with w hw hn
    rw [shift_eq f (p,w),cleared] at hw
    change f (p,0) + w * shift f (p,w) = _ at hw
    rw [hz] at hw
    exact mul_left_cancel₀ (show w ≠ 0 from hn) (add_left_cancel hw)

end KT3.LaurentDivide
end
#print axioms KT3.LaurentDivide.clear_value
#print axioms KT3.LaurentDivide.axis_cleared
#print axioms KT3.LaurentDivide.recover_cleared
