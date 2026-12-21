import ANNS.ChapterIII.SpaceLocalRings
import ANNS.ChapterIII.SpaceVanishingIdeal
import ANNS.ChapterIII.IdealOrder

/-! # Separation along an arbitrary subset of a modeled space

This applies the Krull intersection argument of the singular-curve
project (MinimalStrategyCore) to the ANNS analytic structure sheaf.
No smoothness of the subset is required. -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry AnalyticGeometry
open QuotientCoherence
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

namespace KT3.VanishingPull
noncomputable section
variable {R : LocRingSpC} {S : Set R.space} {x : R.space}

theorem proper_at (hx : x ∈ S) : (vanishing R S).atPoint x ≠ ⊤ := by
  intro h
  have hu : x ∈ (⊤ : Opens R.space) := trivial
  have h1 : germAt R hu 1 ∈ (vanishing R S).atPoint x := h.symm ▸ Submodule.mem_top
  have e := ((vanishing_germ hu 1).mp h1).self_of_nhds hu hx
  exact one_ne_zero ((map_one _).symm.trans e)

theorem separated_at (h : Modeled R) (hx : x ∈ S) {a b : LocalRing R x}
    (he : ∀ m : ℕ, a - b ∈ (vanishing R S).atPoint x ^ (m+2)) : a = b := by
  let := h.noetherian x
  have hm : a - b ∈ ⨅ m : ℕ, (vanishing R S).atPoint x ^ m :=
    by
      simp only [Submodule.mem_iInf]
      exact fun m => Ideal.pow_le_pow_right (Nat.le_add_right m 2) (he m)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (proper_at hx)] at hm
  exact sub_eq_zero.mp hm

end
end KT3.VanishingPull
#print axioms KT3.VanishingPull.proper_at
#print axioms KT3.VanishingPull.separated_at
