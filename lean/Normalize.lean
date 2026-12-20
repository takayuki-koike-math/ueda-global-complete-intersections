import PowerBound

/-!
# Normalizing a counterexample to the inner estimate in Proposition 4.1

The supremum over the inner cover need not be attained. A common scalar
rescales the polar coefficients, constant terms and overlap remainders.
-/

namespace KT3.Laurent
open Filter
open scoped Topology

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The circle bound is tested on the full cover and the conclusion on I. -/
def InnerBound (S : Set (ChartPair E J)) (I : Set J) (C ρ : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (a : J → ℕ → ℂ) (c : J → ℂ),
    (∀ D ∈ S, D.Compatible a c m) →
    ∀ M : ℝ, 0 ≤ M → (∀ j w, ‖w‖ = ρ → ‖poleSum a m j w‖ ≤ M) →
    ∀ j ∈ I, ‖c j‖ ≤ C * M

theorem poleSum_scale (z : ℂ) (a : J → ℕ → ℂ) (m : ℕ) (j : J) (w : ℂ) :
    poleSum (fun i l => z * a i l) m j w = z * poleSum a m j w := by
  simp only [poleSum, Finset.mul_sum, mul_assoc]

private theorem regular_scale {p : E} {idx : E → J} {a : J → ℕ → ℂ} {c : J → ℂ}
    {m : ℕ} (h : regularAtIndex p idx a c m) (z : ℂ) :
    regularAtIndex p idx (fun i l => z * a i l) (fun i => z * c i) m :=
  ⟨fun l hl => analyticAt_const.mul (h.1 l hl), analyticAt_const.mul h.2⟩

theorem ChartPair.Compatible.scale {D : ChartPair E J} {a : J → ℕ → ℂ} {c : J → ℂ}
    {m : ℕ} (h : D.Compatible a c m) (z : ℂ) :
    D.Compatible (fun i l => z * a i l) (fun i => z * c i) m := by
  obtain ⟨hl,hr,r,ha,he⟩ := h
  refine ⟨regular_scale hl z, regular_scale hr z, fun x => z * r x,
    analyticAt_const.mul ha, ?_⟩
  filter_upwards [he] with x hx
  intro hw
  rw [poleSum_scale, poleSum_scale, ← mul_add, ← mul_add, mul_left_comm _ z,
    ← mul_sub, hx hw, mul_left_comm]

/-- Normalize by the positive supremum on I. The final two conditions
characterize the normalized supremum without selecting a maximizer. -/
theorem normalized_counterexample {S : Set (ChartPair E J)} {I : Set J} {C ρ : ℝ}
    (hC : 0 < C)
    (hb : ∀ m : ℕ, 0 < m → ∀ (a : J → ℕ → ℂ) (c : J → ℂ),
      (∀ D ∈ S, D.Compatible a c m) → BddAbove ((fun i => ‖c i‖) '' I))
    (h : ¬ InnerBound S I C ρ) :
    ∃ (m : ℕ) (a : J → ℕ → ℂ) (c : J → ℂ) (M : ℝ), 0 < m ∧
      (∀ D ∈ S, D.Compatible a c m) ∧ 0 ≤ M ∧ M < 1 / C ∧
      (∀ j w, ‖w‖ = ρ → ‖poleSum a m j w‖ ≤ M) ∧
      (∀ j ∈ I, ‖c j‖ ≤ 1) ∧ ∀ t : ℝ, t < 1 → ∃ j ∈ I, t < ‖c j‖ := by
  by_contra hn
  apply h
  intro m hm a c hc M hM hp j hj
  by_contra! hbad
  let K : Set ℝ := (fun i => ‖c i‖) '' I
  let L := sSup K
  have hne : K.Nonempty := ⟨‖c j‖, j, hj, rfl⟩
  have hu (i : J) (hi : i ∈ I) : ‖c i‖ ≤ L :=
    le_csSup (hb m hm a c hc) ⟨i, hi, rfl⟩
  have hlt : C * M < L := hbad.trans_le (hu j hj)
  have hL : 0 < L := (mul_nonneg hC.le hM).trans_lt hlt
  let z : ℂ := (L : ℂ)⁻¹
  have hz (x : ℂ) : ‖z * x‖ = ‖x‖ / L := by
    rw [norm_mul, show z = (L : ℂ)⁻¹ from rfl, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hL, mul_comm, div_eq_mul_inv]
  apply hn
  refine ⟨m, fun i l => z * a i l, fun i => z * c i, M / L, hm,
    fun D hD => (hc D hD).scale z, div_nonneg hM hL.le, ?_, ?_, ?_, ?_⟩
  · rwa [div_lt_div_iff₀ hL hC, one_mul, mul_comm M]
  · intro i w hw
    rw [poleSum_scale, hz]
    exact div_le_div_of_nonneg_right (hp i w hw) hL.le
  · intro i hi
    rw [hz, div_le_one hL]
    exact hu i hi
  · intro t ht
    have htL : t * L < L := (mul_lt_mul_of_pos_right ht hL).trans_eq (one_mul L)
    obtain ⟨y, ⟨i, hi, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne htL
    exact ⟨i, hi, by rw [hz, lt_div_iff₀ hL]; exact hy⟩

end KT3.Laurent

#print axioms KT3.Laurent.ChartPair.Compatible.scale
#print axioms KT3.Laurent.normalized_counterexample
