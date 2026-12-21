module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! # Evaluating weighted coefficients on a compact set -/
@[expose] public section
noncomputable section
open Filter Topology Set

namespace ANNS.CompactCarrier

theorem weighted {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set X} {f : ℕ → X → E} {g : X → E}
    (hK : IsCompact K) (h : TendstoUniformlyOn f g atTop K) {w : X → ℝ}
    (hw : ContinuousOn w K) (L : E →L[ℝ] ℂ) :
    TendstoUniformlyOn (fun i x => w x • L (f i x)) (fun x => w x • L (g x)) atTop K := by
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hw
  have hp : 0 < (|D| * ‖L‖ + 1) := by positivity
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ (div_pos hε hp)] with n hn
  intro x hx
  rw [dist_eq_norm, ← smul_sub, ← map_sub, norm_smul]
  calc
    _ ≤ |D| * (‖L‖ * ‖g x - f n x‖) :=
      mul_le_mul ((hD x hx).trans (le_abs_self _)) (L.le_opNorm _) (norm_nonneg _) (abs_nonneg _)
    _ ≤ (|D| * ‖L‖ + 1) * dist (g x) (f n x) := by
      rw [dist_eq_norm,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ < ε := (lt_div_iff₀' hp).mp (hn x hx)

end ANNS.CompactCarrier
#print axioms ANNS.CompactCarrier.weighted
