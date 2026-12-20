import MixedConnected
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Matching the gauge of Lemma 2.2 to the rotated Montel limit

A single constant per member of the sequence suffices. Phase ratios only have
to be evaluated at one point of each mixed overlap, with eventual identities.
-/

namespace KT3.Laurent
open Filter Set
open scoped Topology
variable {A Y : Type*}

theorem phase_ratio_tendsto {a b t u v : ℕ → ℂ}
    (ht : Tendsto t atTop (𝓝 1)) (hu : Tendsto u atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, b n / a n = t n * Complex.exp (v n - u n)) :
    Tendsto (fun n => b n / a n) atTop (𝓝 1) := by
  have h := ht.mul ((Complex.continuous_exp.tendsto _).comp (hv.sub hu))
  apply Tendsto.congr' (EventuallyEq.symm he)
  simpa only [sub_zero, Complex.exp_zero, mul_one, Function.comp_def] using h

/-- Normalize by the phase of a reference chart. Each edge can use its own
point, and the sequence of reference phases need not converge. -/
theorem match_frames [TopologicalSpace Y] [PreconnectedSpace Y]
    (O I : A → Set Y) (ho : ∀ j, IsOpen (O j)) (hne : ∀ j, (O j).Nonempty)
    (hc : ∀ p, ∃ j, p ∈ O j) (hi : ∀ p, ∃ j, p ∈ I j)
    (a : A → ℕ → ℂ) (ha : ∀ j n, ‖a j n‖ = 1)
    (edge : ∀ j k p, p ∈ O j → p ∈ I k →
      ∃ t u v : ℕ → ℂ, Tendsto t atTop (𝓝 1) ∧ Tendsto u atTop (𝓝 0) ∧
        Tendsto v atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, a k n / a j n = t n * Complex.exp (v n - u n))
    (ref j : A) : Tendsto (fun n => a j n / a ref n) atTop (𝓝 1) := by
  have nz (i : A) (n : ℕ) : a i n ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  let r := fun i k => Tendsto (fun n => a k n / a i n) atTop (𝓝 1)
  have link : ∀ i k p, p ∈ O i → p ∈ I k → r i k := by
    intro i k p hp hq
    obtain ⟨t,u,v,ht,hu,hv,e⟩ := edge i k p hp hq
    exact phase_ratio_tendsto ht hu hv e
  have path := reflTransGen_of_mixed_cover O I ho hne hc hi link ref j
  induction path with
  | refl => simp [div_self, nz]
  | @tail i k _ e ih =>
    have step : Tendsto (fun n => a k n / a i n) atTop (𝓝 1) := by
      rcases e with e | e
      · exact e
      · unfold r at e
        simpa only [inv_div, inv_one] using e.inv₀ one_ne_zero
    have h := step.mul ih
    rw [one_mul] at h
    apply h.congr'
    filter_upwards with n
    exact div_mul_div_cancel₀ (nz i n)

end KT3.Laurent

#print axioms KT3.Laurent.phase_ratio_tendsto
#print axioms KT3.Laurent.match_frames
