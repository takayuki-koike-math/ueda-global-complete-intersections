import FaceDensity

/-! # From the full polar coordinates to the scalar face measure -/
namespace KT3.SerreTube.Face
open Filter Topology MeasureTheory TopologicalSpace Set
open ANNS.BoxFormStokes ANNS.EmbeddedBoundary
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open scoped ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500

variable {Y : Type} [TopologicalSpace Y] {X E : Type}
    [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    {Ω : Set X} {d m n : ℕ} {P : Patch E Ω n} {Γ : Y × ℝ → X}
    {I : Set ℝ} {c : OpenPartialHomeomorph Y (H m)} {Φ : Space n ≃L[ℝ] H m × ℝ}
    {s : Side} {t : ℝ}
    {A : Atlas Y} {b : A.Pure d} (g : Fundamental.Metric b) (hc : A.Admits ⟨m,c⟩)

namespace PolarCoordinates
variable (K : PolarCoordinates P Γ I c Φ s t)

include hc in
theorem jac {z : Space n} (hz : z ∈ windowSet P Γ I c Φ) :
    factor g c Φ z * K.density g (chart c Φ z) = ENNReal.ofReal |(K.L z).det| := by
  have hδ := HodgeVolume.factor_pos g hc hz.1.1
  have he : c (chart c Φ z).1 = (Φ z).1 := c.right_inv hz.1.1
  rw [density,indicator_of_mem (chart_maps hz),ratio,coords_chart hz.1,he,
    factor,← ENNReal.ofReal_mul hδ.le,mul_div_cancel₀ _ hδ.ne']

variable [MeasurableSpace Y] [BorelSpace Y]

theorem aemeasurable (hi : MeasurableSet I) (μ : Measure (Y × ℝ)) :
    AEMeasurable (σ P Γ) (μ.withDensity (K.density g)) := by
  have hs := K.toWindow.measurable hi
  have he : μ.withDensity (K.density g) =
      (μ.restrict (base P Γ I)).withDensity (K.density g) := by
    rw [← withDensity_indicator hs]
    apply withDensity_congr_ae
    filter_upwards with p
    by_cases h : p ∈ base P Γ I <;> simp [density,h]
  rw [he]
  exact (K.toWindow.continuous.aemeasurable hs).mono_ac (withDensity_absolutelyContinuous _ _)

variable [SigmaCompactSpace Y] (hΦ : MeasurePreserving Φ volume volume)

include hc hΦ in
theorem change (hi : MeasurableSet I) :
    (((HodgeVolume.dV g).prod (volume.restrict I)).withDensity (K.density g)).map (σ P Γ) =
      volume.restrict (domain P) := by
  refine strip_change g c hc I Φ hΦ hi (K.density g) (K.measurable g hc hi)
    ?_ (σ P Γ) (K.aemeasurable g hi _) (K.toWindow.meas_window (Φ := Φ) (c := c) hi)
    inter_subset_left K.L (fun _ h => (K.derivative h).hasFDerivWithinAt)
    K.toWindow.inj (fun _ h => K.jac g hc h) ?_ (domain P) ?_
  · filter_upwards with p hp
    by_contra hn
    exact hp (K.cover ((K.density_ne g hc).mp hn)).1
  · filter_upwards [ae_restrict_mem (Φ.continuous.measurable (c.open_target.measurableSet.prod hi))]
      with z hz h
    by_contra hn
    exact h ⟨hz,((K.density_ne g hc).mp hn).2⟩
  · rw [K.toWindow.range_eq K.cover]

end PolarCoordinates

theorem angular_seam (a b : ℝ) :
    volume.restrict (Icc a b) = volume.restrict (Ico a b) := by
  apply Measure.restrict_congr_set
  filter_upwards [show ∀ᵐ x ∂volume, x ≠ b by rw [ae_iff]; simp] with x hx
  exact (show x ∈ Icc a b ↔ x ∈ Ico a b from
    ⟨fun h => ⟨h.1,lt_of_le_of_ne h.2 hx⟩,fun h => ⟨h.1,h.2.le⟩⟩)

end
end KT3.SerreTube.Face

#print axioms KT3.SerreTube.Face.PolarCoordinates.change
#print axioms KT3.SerreTube.Face.angular_seam
