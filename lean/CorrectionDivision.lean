import LaurentDivide

/-! # An analytic order bound gives an analytic multiple of the denominator -/
open Filter Asymptotics
open scoped Topology
namespace KT3.LaurentDivide
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {x : E} {w f : E → ℂ}

theorem factor_of_bound (hf : AnalyticAt ℂ f x) (hw : AnalyticAt ℂ w x)
    (h : f =O[𝓝 x] w) :
    ∃ r : E → ℂ, AnalyticAt ℂ r x ∧ ∀ᶠ z in 𝓝 x, f z = w z * r z := by
  refine ⟨quotient f w,analyticAt hw (hf.eventually_analyticAt.mono fun _ ha _ => ha)
    (fun _ => h.mono nhdsWithin_le_nhds),?_⟩
  obtain ⟨C,hC⟩ := h.bound
  filter_upwards [hC] with z hz
  by_cases hn : w z ≠ 0
  · exact eq hn
  · have h₀ := not_not.mp hn
    rw [h₀,norm_zero,mul_zero] at hz
    rw [h₀,zero_mul]
    exact norm_le_zero_iff.mp hz

theorem factor_of_power (hf : AnalyticAt ℂ f x) (hw : AnalyticAt ℂ w x)
    {m : ℕ} (h : f =O[𝓝 x] (fun z => w z ^ m)) :
    ∃ r : E → ℂ, AnalyticAt ℂ r x ∧ ∀ᶠ z in 𝓝 x, f z = w z ^ m * r z :=
  factor_of_bound hf (hw.pow m) h

end KT3.LaurentDivide
#print axioms KT3.LaurentDivide.factor_of_bound
#print axioms KT3.LaurentDivide.factor_of_power
