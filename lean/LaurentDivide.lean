import Oka.Removable
import Mathlib.Analysis.Asymptotics.Defs

/-! # A single holomorphic quotient from an order-one estimate

The Riemann extension theorem gives local extensions. Taking the limit off
the divisor chooses them consistently, even for an infinite family with no
uniform bounds. No regular-value hypothesis on the denominator is required.
-/
open Filter Asymptotics Metric
open scoped Topology Classical
noncomputable section
namespace KT3.LaurentDivide

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {w f : E → ℂ} {x : E}

/-- The values of the given function on the divisor are deliberately ignored. -/
def quotient (f w : E → ℂ) (x : E) : ℂ :=
  if w x ≠ 0 then f x / w x else
    limUnder (𝓝[{z | w z ≠ 0}] x) (fun z => f z / w z)

omit [NormedSpace ℂ E] in
theorem eq (hx : w x ≠ 0) : f x = w x * quotient f w x := by
  rw [quotient,ite_eq_left hx,mul_div_cancel₀ _ hx]

/-- If the denominator does not vanish identically as a germ, its complement
is dense on a whole neighborhood. -/
theorem dense_near (hw : AnalyticAt ℂ w x) (hn : ¬ ∀ᶠ z in 𝓝 x, w z = 0) :
    ∀ᶠ z in 𝓝 x, (𝓝[{y | w y ≠ 0}] z).NeBot := by
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp hw.eventually_analyticAt
  have ha : AnalyticOnNhd ℂ w (ball x r) := h
  filter_upwards [ball_mem_nhds x hr] with z hz
  by_contra he
  have he' : ∀ᶠ y in 𝓝 z, w y = 0 := by
    have h' : ∀ᶠ _ in 𝓝[{y | w y ≠ 0}] z, False := by rw [not_neBot.mp he]; simp
    filter_upwards [eventually_nhdsWithin_iff.mp h'] with y hy
    exact not_not.mp hy
  apply hn
  filter_upwards [ball_mem_nhds x hr] with y hy
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected hz he' hy

omit [NormedSpace ℂ E] in
theorem agree {g : E → ℂ} (hg : ContinuousAt g x)
    (he : ∀ᶠ z in 𝓝 x, w z ≠ 0 → g z = f z / w z)
    (hd : (𝓝[{z | w z ≠ 0}] x).NeBot) : g x = quotient f w x := by
  unfold quotient
  split
  · exact he.self_of_nhds ‹_›
  · have h : Tendsto (fun z => f z / w z) (𝓝[{z | w z ≠ 0}] x) (𝓝 (g x)) :=
      (hg.tendsto.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_iff.mpr he)
    exact h.limUnder_eq.symm

variable [FiniteDimensional ℂ E]

theorem analyticAt (hw : AnalyticAt ℂ w x)
    (hf : ∀ᶠ z in 𝓝 x, w z ≠ 0 → AnalyticAt ℂ f z)
    (hb : w x = 0 → f =O[𝓝[{z | w z ≠ 0}] x] w) :
    AnalyticAt ℂ (quotient f w) x := by
  by_cases hz : w x = 0
  · by_cases hn : ∀ᶠ z in 𝓝 x, w z = 0
    · apply (analyticAt_const (v := limUnder (⊥ : Filter E) (fun z => f z / w z))).congr
      filter_upwards [eventually_eventually_nhds.mpr hn] with y hy
      have hn' : 𝓝[{z | w z ≠ 0}] y = ⊥ := by
        apply not_neBot.mp
        intro hd
        obtain ⟨z,hz',hnz⟩ := nhdsWithin_neBot.mp hd hy
        exact hnz hz'
      rw [quotient,ite_eq_right (not_not.mpr hy.self_of_nhds),hn']
    obtain ⟨C,hC⟩ := (hb hz).bound
    have h : ∀ᶠ z in 𝓝 x, w z ≠ 0 →
        AnalyticAt ℂ (fun t => f t / w t) z ∧ ‖f z / w z‖ ≤ C := by
      filter_upwards [hf,hw.eventually_analyticAt,eventually_nhdsWithin_iff.mp hC]
        with z h₁ h₂ h₃ hne
      refine ⟨(h₁ hne).div h₂ hne,?_⟩
      rw [norm_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr hne)).mpr (h₃ hne)
    obtain ⟨g,hg,he⟩ := Oka.Extension.riemann hw h
    apply hg.congr
    filter_upwards [hg.eventually_analyticAt,eventually_eventually_nhds.mpr he,
      dense_near hw hn] with y hy he' hd
    exact agree hy.continuousAt he' hd
  · apply ((hf.self_of_nhds hz).div hw hz).congr
    filter_upwards [hw.continuousAt.eventually_ne hz] with y hy
    rw [quotient,ite_eq_left hy]
    rfl

end KT3.LaurentDivide
end
#print axioms KT3.LaurentDivide.eq
#print axioms KT3.LaurentDivide.dense_near
#print axioms KT3.LaurentDivide.agree
#print axioms KT3.LaurentDivide.analyticAt
