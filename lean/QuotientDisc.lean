import ANNS.ChapterIII.MontelSequence
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville

/-!
# Uniform estimates for the regularized difference on transverse discs

Proposition 4.1, Step 2. The index of a disc can include both a chart pair and
a base point. The only estimates on the two meromorphic functions are on a
single fixed outer circle. No pole order occurs in the bounds.
-/

namespace KT3.Laurent
open Filter Metric Complex
open scoped Topology

variable {ι X : Type*} {l : Filter ι} {R ρ : ℝ} {qj qk τ r : ι → X → ℂ → ℂ}

/-- Uniformity includes the auxiliary parameter, with no compactness assumption on it. -/
def OuterOne (l : Filter ι) (R : ℝ) (q : ι → X → ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x w, ‖w‖ = R → ‖q i x w - 1‖ < ε

/-- The estimate for the regularized quotient has only the fixed loss `1/R`. -/
theorem quotient_disc_bound {f g : ℂ → ℂ} {M : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (he : ∀ w, ‖w‖ = R → g w = f w / w)
    (hb : ∀ w, ‖w‖ = R → ‖f w‖ ≤ M)
    {w : ℂ} (hw : ‖w‖ ≤ R) : ‖g w‖ ≤ M / R := by
  have hcl := closure_ball (0 : ℂ) hR.ne'
  have hd : DiffContOnCl ℂ g (ball 0 R) :=
    DifferentiableOn.diffContOnCl (by rw [hcl]; exact hg.differentiableOn)
  refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd ?_ ?_
  · intro z hz
    have heq := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hz)
    rw [he z heq, norm_div, heq]
    exact div_le_div_of_nonneg_right (hb z heq) hR.le
  · rw [hcl]
    exact mem_closedBall_zero_iff.mpr hw

/-- The difference quotient converges uniformly across the divisor.
The formula on the circle suffices, so no quotient at zero is used. -/
theorem quotient_disc_limit (hR : 0 < R)
    (ha : ∀ i x, AnalyticOnNhd ℂ (r i x) (closedBall 0 R))
    (he : ∀ i x w, ‖w‖ = R → r i x w = (τ i x w * qk i x w - qj i x w) / w)
    (hj : OuterOne l R qj) (hk : OuterOne l R qk) (ht : OuterOne l R τ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x w, ‖w‖ ≤ R → ‖r i x w‖ < ε := by
  intro ε hε
  have hc : ContinuousAt (fun a : ℂ × ℂ × ℂ => a.1 * a.2.1 - a.2.2) (1, 1, 1) := by
    fun_prop
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc (ε / 2 * R)
    (mul_pos (half_pos hε) hR)
  filter_upwards [hj δ hδ, hk δ hδ, ht δ hδ] with i hji hki hti
  intro x w hw
  have hb (z : ℂ) (hz : ‖z‖ = R) :
      ‖τ i x z * qk i x z - qj i x z‖ ≤ ε / 2 * R := by
    have hdist : dist (τ i x z, qk i x z, qj i x z) ((1, 1, 1) : ℂ × ℂ × ℂ) < δ := by
      simp only [Prod.dist_eq, max_lt_iff]
      simp only [dist_eq_norm]
      exact ⟨hti x z hz, hki x z hz, hji x z hz⟩
    simpa only [one_mul, sub_self, dist_zero_right] using (hclose hdist).le
  apply lt_of_le_of_lt (quotient_disc_bound (f := fun z => τ i x z * qk i x z - qj i x z)
    hR (ha i x) (he i x) hb hw)
  rw [mul_div_cancel_right₀ _ hR.ne']
  exact half_lt_self hε

/-- Interior Cauchy estimate, simultaneously for all transverse derivative orders. -/
theorem disc_iteratedDeriv_bound {g : ℂ → ℂ} {M : ℝ} (hρ : ρ < R)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) (hb : ∀ w, ‖w‖ ≤ R → ‖g w‖ ≤ M)
    (n : ℕ) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖iteratedDeriv n g w‖ ≤ n.factorial * M / (R - ρ) ^ n := by
  have h : 0 < R - ρ := sub_pos.mpr hρ
  have sub : closedBall w (R - ρ) ⊆ closedBall 0 R := by
    apply closedBall_subset_closedBall'
    rw [dist_zero_right]
    exact (add_le_add le_rfl hw).trans_eq (sub_add_cancel _ _)
  apply norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n h
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ h.ne']
    exact hg.differentiableOn.mono sub
  · exact fun z hz => hb z (mem_closedBall_zero_iff.mp (sub (sphere_subset_closedBall hz)))

/-- Any fixed transverse derivative converges uniformly on a smaller closed disc. -/
theorem quotient_disc_iteratedDeriv_limit (hR : 0 < R) (hρ : ρ < R)
    (ha : ∀ i x, AnalyticOnNhd ℂ (r i x) (closedBall 0 R))
    (he : ∀ i x w, ‖w‖ = R → r i x w = (τ i x w * qk i x w - qj i x w) / w)
    (hj : OuterOne l R qj) (hk : OuterOne l R qk) (ht : OuterOne l R τ) (n : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x w, ‖w‖ ≤ ρ → ‖iteratedDeriv n (r i x) w‖ < ε := by
  intro ε hε
  have hd : 0 < (R - ρ) ^ n := pow_pos (sub_pos.mpr hρ) _
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  let δ := ε / 2 * (R - ρ) ^ n / n.factorial
  have hδ : 0 < δ := div_pos (mul_pos (half_pos hε) hd) hn
  filter_upwards [quotient_disc_limit hR ha he hj hk ht δ hδ] with i hi
  intro x w hw
  apply lt_of_le_of_lt (disc_iteratedDeriv_bound hρ (ha i x) (fun z hz => (hi x z hz).le) n hw)
  unfold δ
  rw [mul_div_cancel₀ _ hn.ne', mul_div_cancel_right₀ _ hd.ne']
  exact half_lt_self hε

section Polydisc

open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.Polydisc

private theorem multiD_zero {n : ℕ} (a : Fin n → ℕ) : multiD a (0 : H n → ℂ) = 0 := by
  have hc (j : Fin n) : coordD j (0 : H n → ℂ) = 0 := by
    funext x
    rw [coordD, fderiv_zero]
    rfl
  unfold multiD
  induction List.finRange n with
  | nil => rfl
  | cons j L ih =>
    rw [mixedD.eq_2, ih]
    exact Function.iterate_fixed (hc j) _

/-- If the extensions are jointly holomorphic in a polydisc chart, the ANNS
Weierstrass theorem gives convergence of all mixed partials on compact subsets,
including derivatives in the base variables. -/
theorem quotient_disc_multiD_limit {n : ℕ} {D K : Set (H n)}
    {qj qk τ r : ℕ → X → ℂ → ℂ}
    (hR : 0 < R) (ha : ∀ i x, AnalyticOnNhd ℂ (r i x) (closedBall 0 R))
    (he : ∀ i x w, ‖w‖ = R → r i x w = (τ i x w * qk i x w - qj i x w) / w)
    (hj : OuterOne atTop R qj) (hk : OuterOne atTop R qk) (ht : OuterOne atTop R τ)
    (b : H n → X) (w : H n → ℂ) (hD : IsOpen D) (hw : ∀ z ∈ D, ‖w z‖ ≤ R)
    (hol : ∀ i, DifferentiableOn ℂ (fun z => r i (b z) (w z)) D)
    (hs : K ⊆ D) (hK : IsCompact K) (a : Fin n → ℕ) :
    TendstoUniformlyOn (fun i => multiD a (fun z => r i (b z) (w z))) 0 atTop K := by
  have hu : TendstoUniformlyOn (fun i z => r i (b z) (w z)) 0 atTop D := by
    refine Metric.tendstoUniformlyOn_iff.mpr ?_
    intro ε hε
    filter_upwards [quotient_disc_limit hR ha he hj hk ht ε hε] with i hi
    intro z hz
    rw [Pi.zero_apply, dist_zero_left]
    exact hi (b z) (w z) (hw z hz)
  have h := (weierstrass hD hol hu.tendstoLocallyUniformlyOn).2 a
  rw [multiD_zero] at h
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hD).mp h K hs hK

end Polydisc

section SimplePole

variable {A F : Type*}

/-- Finite partition identity in a fixed local frame. Here `d j` stands for
the wedge of the partition differential with the smooth numerator of the form.
Only the terms active at the point require a difference identity. -/
theorem cancel_simple_pole_sum [AddCommGroup F] [Module ℂ F]
    (s : Finset A) {w b : ℂ} (hw : w ≠ 0) (q u : A → ℂ) (d : A → F)
    (hd : ∑ j ∈ s, d j = 0) (he : ∀ j ∈ s, d j ≠ 0 → q j - b = w * u j) :
    ∑ j ∈ s, q j • (w⁻¹ • d j) = ∑ j ∈ s, u j • d j := by
  have hz : ∑ j ∈ s, b • (w⁻¹ • d j) = 0 := by
    rw [← Finset.smul_sum, ← Finset.smul_sum, hd, smul_zero, smul_zero]
  rw [← sub_zero (∑ j ∈ s, q j • (w⁻¹ • d j)), ← hz, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  by_cases h : d j = 0
  · simp only [h, smul_zero, sub_zero]
  · rw [← sub_smul, he j hj h, smul_smul, mul_comm w, mul_inv_cancel_right₀ hw]

open scoped ContDiff

/-- Coefficientwise smooth extension across the divisor after cancellation. -/
theorem extend_simple_pole_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (s : Finset A) (U : Set E) (w b : E → ℂ) (q u : A → E → ℂ) (d : A → E → F)
    (hu : ∀ j ∈ s, ContDiffOn ℝ ∞ (u j) U) (hd : ∀ j ∈ s, ContDiffOn ℝ ∞ (d j) U)
    (hz : ∀ x ∈ U, ∑ j ∈ s, d j x = 0)
    (he : ∀ x ∈ U, w x ≠ 0 → ∀ j ∈ s, d j x ≠ 0 → q j x - b x = w x * u j x) :
    ContDiffOn ℝ ∞ (fun x => ∑ j ∈ s, u j x • d j x) U ∧
    ∀ x ∈ U, w x ≠ 0 → ∑ j ∈ s, q j x • ((w x)⁻¹ • d j x) = ∑ j ∈ s, u j x • d j x := by
  constructor
  · exact ContDiffOn.sum fun j hj => (hu j hj).smul (hd j hj)
  · exact fun x hx hw => cancel_simple_pole_sum s hw (fun j => q j x)
      (fun j => u j x) (fun j => d j x) (hz x hx) (he x hx hw)

/-- The extended sum tends uniformly to zero provided the smooth factors
are uniformly bounded in total norm on the region of interest. -/
theorem regular_sum_limit [NormedAddCommGroup F] [NormedSpace ℂ F]
    (s : Finset A) (u : ι → A → X → ℂ) (d : ι → A → X → F)
    {M : ℝ} (hM : 0 < M) (hb : ∀ i x, ∑ j ∈ s, ‖d i j x‖ ≤ M)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ j ∈ s, ∀ x, d i j x ≠ 0 → ‖u i j x‖ < ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ x, ‖∑ j ∈ s, u i j x • d i j x‖ < ε := by
  intro ε hε
  let δ := ε / 2 / M
  have hδ : 0 < δ := div_pos (half_pos hε) hM
  filter_upwards [hu δ hδ] with i hi
  intro x
  calc
    _ ≤ ∑ j ∈ s, ‖u i j x • d i j x‖ := norm_sum_le _ _
    _ ≤ δ * ∑ j ∈ s, ‖d i j x‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [norm_smul]
      by_cases h : d i j x = 0
      · simp only [h, norm_zero, mul_zero, le_rfl]
      · exact mul_le_mul_of_nonneg_right (hi j hj x h).le (norm_nonneg _)
    _ ≤ δ * M := mul_le_mul_of_nonneg_left (hb i x) hδ.le
    _ < ε := by rw [show δ = ε / 2 / M from rfl, div_mul_cancel₀ _ hM.ne']; exact half_lt_self hε

end SimplePole
end KT3.Laurent

#print axioms KT3.Laurent.quotient_disc_bound
#print axioms KT3.Laurent.quotient_disc_limit
#print axioms KT3.Laurent.disc_iteratedDeriv_bound
#print axioms KT3.Laurent.quotient_disc_iteratedDeriv_limit
#print axioms KT3.Laurent.quotient_disc_multiD_limit
#print axioms KT3.Laurent.cancel_simple_pole_sum
#print axioms KT3.Laurent.extend_simple_pole_sum
#print axioms KT3.Laurent.regular_sum_limit