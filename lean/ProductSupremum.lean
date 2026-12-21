import ProductInput

/-! # The supremum norms in the uniform Laurent estimate

Take suprema in the extended nonnegative reals. This includes open
coordinate balls and never requires a maximizing point. -/
namespace KT3.SerreRestriction
open CategoryTheory TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open KT3.Leading
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6000

namespace StepTwo.ProductCover

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {J : Type} {O : J → Opens Y} {i : A.object ⟶ AX.object}
    {n : ℕ} {P : ProductCover i O n} {cov : iSup O = ⊤}
open scoped ENNReal

theorem Bound.lower_radius {C ρ r : ℝ} (h : P.Bound cov C ρ)
    (hr : 0 < r) (hle : r ≤ ρ) : P.Bound cov C r := by
  intro D M hM hb
  apply h D M hM
  intro j p hp w hw
  exact PrincipalPart.exterior hr
    (fun z hz => hb j p hp z (mem_sphere_zero_iff_norm.mp hz)) (hle.trans_eq hw.symm)

namespace Datum
variable (D : P.Datum cov)

def constantNorm : ℝ≥0∞ :=
  ⨆ j, ⨆ p, ⨆ (_ : p ∈ O j), ENNReal.ofReal ‖D.coeff 0 j p‖

def principalNorm (ρ : ℝ) : ℝ≥0∞ :=
  ⨆ j, ⨆ p, ⨆ (_ : p ∈ O j), ⨆ w : ℂ, ⨆ (_ : ‖w‖ = ρ),
    ENNReal.ofReal ‖PrincipalPart.part D.ν (fun l => D.coeff (l+1) j p) w‖

theorem circle_iff {ρ M : ℝ} (hM : 0 ≤ M) :
    D.principalNorm ρ ≤ ENNReal.ofReal M ↔ CircleBound O D.ν D.coeff ρ M := by
  simp only [principalNorm,iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hM,CircleBound]

theorem constant_iff {M : ℝ} (hM : 0 ≤ M) :
    D.constantNorm ≤ ENNReal.ofReal M ↔ ∀ j p, p ∈ O j → ‖D.coeff 0 j p‖ ≤ M := by
  simp only [constantNorm,iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hM]

end Datum

theorem bound_iff_norm {C ρ : ℝ} (hc : 0 < C) :
    P.Bound cov C ρ ↔ ∀ D : P.Datum cov,
      D.constantNorm ≤ ENNReal.ofReal C * D.principalNorm ρ := by
  constructor
  · intro h D
    by_cases ht : D.principalNorm ρ = ⊤
    · rw [ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne']
      exact le_top
    have hb := (D.circle_iff (ρ := ρ) (ENNReal.toReal_nonneg (a := D.principalNorm ρ))).mp
      (le_of_eq (ENNReal.ofReal_toReal ht).symm)
    have h' := (D.constant_iff (mul_nonneg hc.le ENNReal.toReal_nonneg)).mpr
      (h D _ ENNReal.toReal_nonneg hb)
    rwa [ENNReal.ofReal_mul hc.le,ENNReal.ofReal_toReal ht] at h'
  · intro h D M hM hb
    apply (D.constant_iff (mul_nonneg hc.le hM)).mp
    rw [ENNReal.ofReal_mul hc.le]
    exact (h D).trans (mul_le_mul_of_nonneg_left ((D.circle_iff hM).mpr hb) (by exact bot_le))

end StepTwo.ProductCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.Bound.lower_radius
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.Datum.circle_iff
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.bound_iff_norm
