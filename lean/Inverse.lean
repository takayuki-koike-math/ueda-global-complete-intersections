import Majorant
import UedaTypeLinearization.MinimalStrategyCore

/-! Local analytic realization once the correction coefficients have been
bounded. This is a theorem on one chart. It does not assume a convergent
series, solve the coefficient equations, or assert gluing on overlaps. -/

namespace KT3.Inverse
open KT3.Majorant Ueda Filter
open scoped Topology ContDiff

theorem shifted_summable {β d : ℝ} (hβ : 0 < β) (hd : 0 < d) :
    ∃ R : ℝ, 0 < R ∧ Summable (fun n : ℕ => coeff β d (n+1) * R^(n+2)) := by
  obtain ⟨R,hR,h⟩ := coeff_summable hβ hd
  refine ⟨R,hR,?_⟩
  have hh := ((summable_nat_add_iff 1).mpr h).mul_right R
  exact hh.congr (fun n => by simp only [pow_succ, mul_assoc])

variable {P W : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

/-- Given the explicit majorant inequality at each order, obtain the
normalized inverse germ, with its derivative, uniqueness and zero set. -/
theorem local_inverse {C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ)
    (s : P → W) (a : P) (c : ∀ n, P → W [×(n + 2)]→L[ℂ] W)
    (U : Set P) (hU : IsOpen U) (ha : a ∈ U)
    (hs : ContDiffOn ℂ ∞ s U) (h0 : s a = 0)
    (hc : ∀ n, ContDiffOn ℂ ∞ (c n) U)
    (hb : ∀ n x, x ∈ U → ‖c n x‖ ≤ coeff (C/ρ) (1/ρ) (n+1)) :
    ∃ u : P → W, (∀ᶠ x in 𝓝 a, ContDiffAt ℂ ∞ u x) ∧ u a = 0 ∧
      HasFDerivAt u (fderiv ℂ s a) a ∧
      (∀ᶠ x in 𝓝 a, u x + nonlinearSeries c (x,u x) = s x) ∧
      (∀ᶠ x in 𝓝 a, u x = 0 ↔ s x = 0) ∧
      (∀ᶠ z in 𝓝 (a,(0 : W)), z.2 + nonlinearSeries c z = s z.1 ↔ u z.1 = z.2) := by
  obtain ⟨R,hR,hA⟩ := shifted_summable (div_pos hC hρ) (div_pos zero_lt_one hρ)
  obtain ⟨u,_,hu,hua,_,he,_,hz,hdu,huniq⟩ :=
    exists_holomorphic_solution_germ_of_coefficient_majorant s a c U hU ha hs h0
      R hR _ hA hc hb
  exact ⟨u,hu.mono (fun _ h => h.1),hua,hdu,he,hz.mono (fun _ h => h.1),huniq⟩

end KT3.Inverse

#print axioms KT3.Inverse.shifted_summable
#print axioms KT3.Inverse.local_inverse
