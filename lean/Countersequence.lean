import MixedDisc
import Normalize
import Linearize

/-!
# The normalized countersequence for the power case of Proposition 4.1

Only powers of the fixed transition functions are needed for §4.3.
The index n starts at 0, so μ = n+1. The pole order is allowed to vary
independently of n. We never require a maximum on the open inner cover.
-/
namespace KT3.Laurent
open Filter
open scoped Topology
noncomputable section

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {S : Set (ChartPair E J)} {I : Set J} {R ρ ρ₀ C : ℝ}

theorem InnerBound.toPowerBound (hi : InnerBound S I C ρ)
    (hd : MixedCover S I R ρ) (hR : 0 < R) (hρ : 0 < ρ) : PowerBound S (C+1) ρ := by
  intro m hm a c hc M hM hp j
  rw [add_mul,one_mul]
  exact hd.outer hR hρ hc hp (hi m hm a c hc M hM hp) j

structure ExampleAt (S : Set (ChartPair E J)) (I : Set J) (ρ : ℝ) (n : ℕ) where
  m : ℕ
  a : J → ℕ → ℂ
  c : J → ℂ
  M : ℝ
  positive : 0 < m
  compatible : ∀ D ∈ S, D.Compatible a c m
  small : M < 1 / ((n : ℝ)+1)
  circle : ∀ j w, ‖w‖ = ρ → ‖poleSum a m j w‖ ≤ M
  inner : ∀ j ∈ I, ‖c j‖ ≤ 1
  sharp : ∀ t : ℝ, t < 1 → ∃ j ∈ I, t < ‖c j‖
  outer : ∀ j, ‖c j‖ ≤ 1 + 1 / ((n : ℝ)+1)

def InnerBounded (S : Set (ChartPair E J)) (I : Set J) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ (a : J → ℕ → ℂ) (c : J → ℂ),
    (∀ D ∈ S, D.Compatible a c m) → BddAbove ((fun i => ‖c i‖) '' I)

/-- (4.9) with a freely varying pole order. -/
theorem example_at (hb : InnerBounded S I) (hR : 0 < R) (hρ : 0 < ρ)
    (hd : MixedCover S I R ρ) (n : ℕ) (h : ¬ InnerBound S I ((n:ℝ)+1) ρ) :
    Nonempty (ExampleAt S I ρ n) := by
  obtain ⟨m,a,c,M,hm,hc,_,hlt,hp,hu,hnear⟩ :=
    normalized_counterexample (by positivity : 0 < (n:ℝ)+1) hb h
  exact ⟨⟨m,a,c,M,hm,hc,hlt,hp,hu,hnear,fun j =>
    (hd.outer hR hρ hc hp hu j).trans (add_le_add le_rfl hlt.le)⟩⟩

def shrinking (ρ₀ : ℝ) (n : ℕ) : ℝ := ρ₀ / ((n:ℝ)+1)

theorem shrinking_mem (hr : 0 < ρ₀) (n : ℕ) :
    0 < shrinking ρ₀ n ∧ shrinking ρ₀ n ≤ ρ₀ := by
  unfold shrinking
  exact ⟨by positivity, div_le_self hr.le (by simp)⟩

theorem shrinking_zero (ρ₀ : ℝ) : Tendsto (shrinking ρ₀) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_mono
    (f := fun n : ℕ => (n:ℝ)) (fun _ => le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop)

abbrev Countersequence (S : Set (ChartPair E J)) (I : Set J) (ρ₀ : ℝ) :=
  ∀ n : ℕ, ExampleAt S I (shrinking ρ₀ n) n

theorem countersequence (hb : InnerBounded S I) (hR : 0 < R) (hr : 0 < ρ₀)
    (hd : ∀ r, 0 < r → r ≤ ρ₀ → MixedCover S I R r)
    (failure : ¬ ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ ρ₀ ∧ InnerBound S I C ρ) :
    Nonempty (Countersequence S I ρ₀) := by
  refine ⟨fun n => Classical.choice ?_⟩
  obtain ⟨hpos,hle⟩ := shrinking_mem hr n
  apply example_at hb hR hpos (hd _ hpos hle) n
  exact fun h => failure ⟨_,_,by positivity,hpos,hle,h⟩

/-- Uniform decay simultaneously at every chart and base point,
even on the entire exterior of any fixed positive radius. -/
theorem exterior_decay (hr : 0 < ρ₀) (X : Countersequence S I ρ₀)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ j w, ε ≤ ‖w‖ → ‖poleSum (X n).a (X n).m j w‖ < δ := by
  filter_upwards [(shrinking_zero ρ₀).eventually (gt_mem_nhds hε),
    (shrinking_zero 1).eventually (gt_mem_nhds hδ)] with n hn hs
  intro j w hw
  exact lt_of_le_of_lt (poleSum_exterior (shrinking_mem hr n).1 (X n).circle j (hn.le.trans hw))
    ((X n).small.trans hs)

/-- Remaining analytic obstacle expressed as exclusion of the
normalized sequences. The radius and bound are then independent of m. -/
theorem power_bound_of_no_sequence (hb : InnerBounded S I) (hR : 0 < R) (hr : 0 < ρ₀)
    (hd : ∀ r, 0 < r → r ≤ ρ₀ → MixedCover S I R r)
    (exclude : IsEmpty (Countersequence S I ρ₀)) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ ρ₀ ∧ PowerBound S C ρ := by
  have hi : ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ ρ₀ ∧ InnerBound S I C ρ :=
    Classical.byContradiction fun failure =>
      exclude.false (Classical.choice (countersequence hb hR hr hd failure))
  obtain ⟨C,r,hC,hp,hl,h⟩ := hi
  exact ⟨C+1,r,by positivity,hp,hl,h.toPowerBound (hd r hp hl) hR hp⟩

end
end KT3.Laurent

#print axioms KT3.Laurent.InnerBound.toPowerBound
#print axioms KT3.Laurent.example_at
#print axioms KT3.Laurent.countersequence
#print axioms KT3.Laurent.exterior_decay
#print axioms KT3.Laurent.power_bound_of_no_sequence
