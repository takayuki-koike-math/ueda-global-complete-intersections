import FaceJacobian

/-! # Scalar transport in Hermitian base coordinates and one angular variable -/
namespace KT3.SerreTube.Face
open Filter Topology MeasureTheory TopologicalSpace Set
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open scoped ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 510000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 5800

private theorem map_density {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {f : E → F} (hf : Measurable f)
    {w : F → ℝ≥0∞} (hw : AEMeasurable w (μ.map f)) :
    (μ.map f).withDensity w = (μ.withDensity (w ∘ f)).map f := by
  rw [withDensity_congr_ae hw.ae_eq_mk,
    HodgeVolume.map_weighted hf.aemeasurable hw.measurable_mk]
  apply congrArg (Measure.map f)
  apply withDensity_congr_ae
  filter_upwards [ae_of_ae_map hf.aemeasurable hw.ae_eq_mk] with x hx
  exact hx.symm

variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SigmaCompactSpace Y] {d m n : ℕ} {A : Atlas Y} {b : A.Pure d}
    (g : Fundamental.Metric b) (c : OpenPartialHomeomorph Y (H m))
    (hc : A.Admits ⟨m,c⟩) (I : Set ℝ)
    (Φ : Space n → H m × ℝ) (hΦ : MeasurePreserving Φ volume volume)

def strip := Φ ⁻¹' (c.target ×ˢ I)

def chart := Prod.map c.symm id ∘ Φ

def factor (z : Space n) := ENNReal.ofReal (HodgeVolume.factor g c (Φ z).1)

include hc hΦ in
theorem strip_volume (hi : MeasurableSet I) :
    let ν := volume.restrict (strip c I Φ)
    AEMeasurable (chart c Φ) ν ∧ AEMeasurable (factor g c Φ) ν ∧
      ((HodgeVolume.dV g).prod (volume.restrict I)).restrict (c.source ×ˢ univ) =
        (ν.withDensity (factor g c Φ)).map (chart c Φ) := by
  let ν := volume.restrict (strip c I Φ)
  let τ := volume.restrict (c.target ×ˢ I)
  let w := fun z : H m × ℝ => ENNReal.ofReal (HodgeVolume.factor g c z.1)
  let p := Prod.map c.symm (id : ℝ → ℝ)
  have hν : ν.map Φ = τ := by
    rw [show ν = volume.restrict (Φ ⁻¹' (c.target ×ˢ I)) from rfl,
      ← Measure.restrict_map hΦ.measurable (c.open_target.measurableSet.prod hi),hΦ.map_eq]
  have hτ : τ = (volume.restrict c.target).prod (volume.restrict I) :=
    (Measure.prod_restrict _ _).symm
  have hp : AEMeasurable p (ν.map Φ) := by
    rw [hν,hτ]
    exact (c.continuousOn_symm.aemeasurable c.open_target.measurableSet).prodMap
      measurable_id.aemeasurable
  have hw : AEMeasurable w (ν.map Φ) := by
    rw [hν,hτ]
    exact ((HodgeVolume.factor_smooth g hc).continuousOn.aemeasurable
      c.open_target.measurableSet).ennreal_ofReal.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  refine ⟨hp.comp_aemeasurable hΦ.measurable.aemeasurable,
    hw.comp_aemeasurable hΦ.measurable.aemeasurable,?_⟩
  rw [product_patch g c hc]
  change (τ.withDensity w).map p = (ν.withDensity (w ∘ Φ)).map (p ∘ Φ)
  have hp' := hp.mono_ac (withDensity_absolutelyContinuous _ w)
  rw [map_density hΦ.measurable hw] at hp'
  rw [← hν,map_density hΦ.measurable hw,hp'.map_map_of_aemeasurable hΦ.measurable.aemeasurable]

include hc hΦ in
/-- Supply the measure component of Face.Transport by an ordinary derivative
calculation on a chart of Y times the angular interval. -/
theorem strip_change (hi : MeasurableSet I)
    (ρ : Y × ℝ → ℝ≥0∞) (hρ : Measurable ρ)
    (hz : ∀ᵐ z ∂((HodgeVolume.dV g).prod (volume.restrict I)), z.1 ∉ c.source → ρ z = 0)
    (σ : Y × ℝ → Space n)
    (hσ : AEMeasurable σ (((HodgeVolume.dV g).prod (volume.restrict I)).withDensity ρ))
    {T : Set (Space n)} (ht : MeasurableSet T) (hts : T ⊆ strip c I Φ)
    (L : Space n → Space n →L[ℝ] Space n)
    (hd : ∀ z ∈ T, HasFDerivWithinAt (σ ∘ chart c Φ) (L z) T z)
    (hinj : InjOn (σ ∘ chart c Φ) T)
    (hj : ∀ z ∈ T, factor g c Φ z * ρ (chart c Φ z) = ENNReal.ofReal |(L z).det|)
    (ho : ∀ᵐ z ∂volume.restrict (strip c I Φ), z ∉ T → ρ (chart c Φ z) = 0)
    (U : Set (Space n)) (hr : (σ ∘ chart c Φ) '' T =ᵐ[volume] U) :
    (((HodgeVolume.dV g).prod (volume.restrict I)).withDensity ρ).map σ =
      volume.restrict U := by
  obtain ⟨hp,hw,hv⟩ := strip_volume g c hc I Φ hΦ hi
  exact jacobian _ (c.open_source.measurableSet.prod MeasurableSet.univ)
    _ hp _ hw hv ρ hρ (hz.mono fun z h hh => h fun hs => hh ⟨hs,trivial⟩)
    σ hσ ht hts L hd hinj hj ho U hr

end
end KT3.SerreTube.Face

#print axioms KT3.SerreTube.Face.strip_volume
#print axioms KT3.SerreTube.Face.strip_change
