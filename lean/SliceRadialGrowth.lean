import SliceRadialSeries
import Convergence

/-! # Two sources for the one-variable hypothesis of Section 3

For a fixed direction, either Cauchy data on a common circle or the
estimate of Section 4.1 gives the input of Cover.slice_convergence.
Both the radius and the resulting constant may depend on the direction.
-/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
namespace KT3.CI
noncomputable section

open ANNS.ChapterIII.FiberExpansion.Laurent
variable {Y : TopCat.{0}} {I J : Type} {U : J → Opens Y} {r : ℕ}
    {F : Coefficients U (Fin (r+1))} {j : I → J} {y : I → Y} {v : H r}

theorem radial_base {a : I → ℕ → ℂ} {A D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hb : ∀ i d, ‖a i d‖ ≤ A * D^(d+1)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i d, ‖a i d‖ ≤ M^(d+1) := by
  have h : 1 ≤ max 1 A := le_max_left _ _
  refine ⟨max 1 A * max 1 D,one_le_mul_of_one_le_of_one_le h (le_max_left _ _),?_⟩
  intro i d
  rw [mul_pow]
  have hu : A ≤ max 1 A ^ (d+1) := by
    rw [pow_succ]
    exact (le_max_right 1 A).trans (le_mul_of_one_le_left (zero_le_one.trans h) (one_le_pow₀ h))
  exact (hb i d).trans (mul_le_mul hu (pow_le_pow_left₀ hD (le_max_right _ _) _)
    (pow_nonneg hD _) (hA.trans hu))

theorem growth_of_estimate {f : I → ℕ → ℂ} {C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ)
    (hf : KT3.Laurent.UniformEstimate f C ρ)
    (he : ∀ w d, sliceCoeff F (j w) (y w) v d = f w (d+1)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ w d, ‖sliceCoeff F (j w) (y w) v d‖ ≤ M^(d+1) := by
  obtain ⟨A,D,hA,hD,hb⟩ := hf.exponential_bound hC hρ
  refine radial_base (a := fun w d => sliceCoeff F (j w) (y w) v d) hA.le hD.le ?_
  intro w d
  rw [he]
  exact hb _ (Nat.succ_pos d) w

theorem growth_of_circles {f : I → ℂ → ℂ} {C R : ℝ} (hC : 0 < C) (hR : 0 < R)
    (hf : ∀ w, ∀ z ∈ Loop R, ‖f w z‖ ≤ C)
    (he : ∀ w d, sliceCoeff F (j w) (y w) v d = coefficient R (f w) (↑(d+2 : ℕ))) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ w d, ‖sliceCoeff F (j w) (y w) v d‖ ≤ M^(d+1) := by
  refine radial_base (a := fun w d => sliceCoeff F (j w) (y w) v d)
    (A := C * R⁻¹) (D := R⁻¹) (by positivity) (by positivity) ?_
  intro w d
  rw [he]
  refine (coefficient_bound hR _ (hf w)).trans_eq ?_
  rw [zpow_neg,zpow_natCast,← inv_pow,pow_succ R⁻¹ (d+1)]
  ring

end
end KT3.CI
#print axioms KT3.CI.radial_base
#print axioms KT3.CI.growth_of_estimate
#print axioms KT3.CI.growth_of_circles
