import CorrectionBoundsWeighted
import CorrectionBoundsDisk
import CorrectionBoundsValue

/-! # Uniform estimates for the correction coefficients and their convergent series -/
set_option maxHeartbeats 500000
namespace KT3.Laurent
open Filter
open scoped Topology
noncomputable section
variable {J : Type} {f : J → ℕ → ℂ} {C ρ : ℝ}

theorem majorant_eq {t : ℝ}
    (hs : Summable (fun n : ℕ => Majorant.coeff (C/ρ) (1/ρ) n * t^n)) :
    majorantValue C ρ t = 2 * majorantValue C ρ t ^ 2 +
      t / ρ * majorantValue C ρ t + C * t / ρ := by
  let P := PowerSeries.mk (Majorant.coeff (C/ρ) (1/ρ))
  have he : RealSeries.Evaluates P t (majorantValue C ρ t) := by
    unfold RealSeries.Evaluates P
    simp only [PowerSeries.coeff_mk]
    exact ⟨hs.hasSum,hs.norm⟩
  refine (he.quadratic (Majorant.formal_equation (C/ρ) (1/ρ))).trans ?_
  ring

theorem CommonDisk.quadratic {R : ℝ} (h : CommonDisk f C ρ R)
    (t : ℝ) (ht : 0 ≤ t) (hr : t ≤ R) :
    majorantValue C ρ t = 2 * majorantValue C ρ t ^ 2 +
      t / ρ * majorantValue C ρ t + C * t / ρ :=
  majorant_eq (h.converges t ht hr)

/-- The first two stages, the coefficientwise induction with all weights
retained, the exponential bound and convergence on a common disk. -/
structure Majorized (f : J → ℕ → ℂ) (C ρ : ℝ) : Prop where
  first : correctionSize f 1 ≤ C / ρ
  second : correctionSize f 2 ≤
    C * (1 / (2 * ρ^2) + correctionSize f 1 / ρ) + correctionSize f 1 ^ 2 / 2
  principal : ∀ (m : ℕ) (j : J) (w : ℂ), ‖w‖ = ρ →
    ‖principalValue (previous (f j) m) m w‖ ≤ poleEstimate f ρ m
  known_part : ∀ (m : ℕ) (j : J), ‖known (previous (f j) m) m‖ ≤ logEstimate f m
  recurrence : ∀ m : ℕ, 1 ≤ m →
    correctionSize f m ≤ C * poleEstimate f ρ m + logEstimate f m
  pointwise : ∀ m : ℕ, 1 ≤ m → ∀ j : J, ‖f j m‖ ≤ correctionSize f m
  bound : ∀ m : ℕ, 1 ≤ m → correctionSize f m ≤ Majorant.coeff (C/ρ) (1/ρ) m
  exponential : ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ m : ℕ, 1 ≤ m →
    correctionSize f m ≤ A * D^m
  convergence : ∃ R, CommonDisk f C ρ R

theorem UniformEstimate.majorized [Nonempty J] (h : UniformEstimate f C ρ)
    (hC : 0 < C) (hρ : 0 < ρ) : Majorized f C ρ := by
  obtain ⟨A,D,hA,hD,hb⟩ := h.exponential_bound hC hρ
  exact ⟨h.size_first hC hρ,h.size_second hC hρ,
    h.principal_weighted hC hρ,h.known_weighted hC hρ,
    h.size_recurrence hC hρ,h.le_size hC hρ,h.size_bound hC hρ,
    ⟨A,D,hA,hD,fun m hm => correctionSize_le (hb m hm)⟩,h.common_disk hC hρ⟩

end
end KT3.Laurent
#print axioms KT3.Laurent.majorant_eq
#print axioms KT3.Laurent.CommonDisk.quadratic
#print axioms KT3.Laurent.UniformEstimate.majorized
