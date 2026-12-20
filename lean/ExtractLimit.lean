import MontelLimit
import FiniteMontel

/-!
# Extracting a nonzero holomorphic limit from (4.9)

Use a single subsequence on every chart. The chart functions u may be
written in any unitary frames, provided that their norms agree with
the corresponding coefficient values in the normalized sequence.
-/
namespace KT3.Laurent
open Filter
open scoped Topology
noncomputable section

variable {E J A : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Fintype A] {n : ℕ} {S : Set (ChartPair E J)} {I : Set J} {ρ₀ : ℝ}
local notation "V" => (Fin n → ℂ)

theorem extract_limit (X : Countersequence S I ρ₀)
    {U K : A → Set V} (ho : ∀ j, IsOpen (U j))
    (hc : ∀ j, IsCompact (K j)) (hs : ∀ j, K j ⊆ U j)
    (idx : A → V → J) (cover : ∀ i ∈ I, ∃ j, ∃ x ∈ K j, idx j x = i)
    {u : A → ℕ → V → ℂ} (hf : ∀ j k, DifferentiableOn ℂ (u j k) (U j))
    (he : ∀ j k x, x ∈ U j → ‖u j k x‖ = ‖(X k).c (idx j x)‖) :
    ∃ (g : A → V → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ j, AnalyticOnNhd ℂ (g j) (U j) ∧
        TendstoLocallyUniformlyOn (u j ∘ φ) (g j) atTop (U j)) ∧
      (∀ j, ∀ x ∈ U j, ‖g j x‖ ≤ 1) ∧ ∃ j, ∃ x ∈ K j, ‖g j x‖ = 1 := by
  have hb (j : A) (k : ℕ) (x : V) (hx : x ∈ U j) : ‖u j k x‖ ≤ 2 := by
    rw [he j k x hx]
    have h := (shrinking_mem zero_lt_one k).2
    unfold shrinking at h
    exact ((X k).outer _).trans (by linarith)
  obtain ⟨g,φ,hφ,hg⟩ := KT3.finite_montel U ho u hf hb
  exact ⟨g,φ,hφ,hg,montel_norm_one X ho hc hs idx cover he hφ
    (fun j => (hg j).1.continuousOn) (fun j => (hg j).2)⟩

end
end KT3.Laurent
#print axioms KT3.Laurent.extract_limit
