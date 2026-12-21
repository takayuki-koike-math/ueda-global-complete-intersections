module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-! # Passing to a limit on a fixed compact carrier in a possibly unbounded chart -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set

namespace ANNS.CompactCarrier

theorem integral {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {U K : Set X} {f : ℕ → X → ℂ} {g : X → ℂ}
    (hu : MeasurableSet U) (hk : IsCompact K) (hs : K ⊆ U)
    (hf : ∀ n, IntegrableOn (f n) U μ) (hg : IntegrableOn g U μ)
    (hz : ∀ n, ∀ x ∈ U, x ∉ K → f n x = g x)
    (h : TendstoUniformlyOn f g atTop K) :
    Tendsto (fun n => ∫ x in U, f n x ∂μ) atTop (𝓝 (∫ x in U, g x ∂μ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hm : 0 ≤ μ.real K := measureReal_nonneg
  let δ := ε / (μ.real K + 1)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ hd] with n hn
  have he : (∫ x in U, f n x - g x ∂μ) = ∫ x in K, f n x - g x ∂μ := by
    rw [← inter_eq_self_of_subset_right hs, ← setIntegral_indicator hk.measurableSet]
    apply setIntegral_congr_fun hu
    intro x hx
    by_cases hx' : x ∈ K
    · rw [indicator_of_mem hx']
    · simp only [indicator_of_notMem hx',hz n x hx hx',sub_self]
  rw [dist_eq_norm,← integral_sub (hf n) hg,he]
  refine lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const hk.measure_lt_top
    (fun x hx => show ‖f n x - g x‖ ≤ δ by rw [← dist_eq_norm,dist_comm]; exact (hn x hx).le)) ?_
  calc
    _ < δ * (μ.real K + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hd
    _ = ε := div_mul_cancel₀ ε (by positivity)

end ANNS.CompactCarrier
#print axioms ANNS.CompactCarrier.integral
