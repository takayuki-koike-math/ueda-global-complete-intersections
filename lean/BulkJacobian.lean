import FaceJacobian
import BulkMeasure

/-! # Scalar transport in Hermitian coordinates of an exterior patch -/
namespace KT3.SerreTube.Bulk
open ANNS.BoxFormStokes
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

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SigmaCompactSpace X] {d m n : ℕ} {A : Atlas X} {b : A.Pure d}
    (g : Fundamental.Metric b) (c : OpenPartialHomeomorph X (H m))
    (hc : A.Admits ⟨m,c⟩)
    (Φ : Model n ≃L[ℝ] H m) (hΦ : MeasurePreserving Φ volume volume)

def chart := c.symm ∘ Φ

def factor (z : Model n) := ENNReal.ofReal (HodgeVolume.factor g c (Φ z))

include hc hΦ in
theorem patch_volume :
    let ν := volume.restrict (Φ ⁻¹' c.target)
    AEMeasurable (chart c Φ) ν ∧ AEMeasurable (factor g c Φ) ν ∧
      (HodgeVolume.dV g).restrict c.source = (ν.withDensity (factor g c Φ)).map (chart c Φ) := by
  let ν := volume.restrict (Φ ⁻¹' c.target)
  let τ := volume.restrict c.target
  let w := fun z : H m => ENNReal.ofReal (HodgeVolume.factor g c z)
  have hν : ν.map Φ = τ := by
    rw [show ν = volume.restrict (Φ ⁻¹' c.target) from rfl,
      ← Measure.restrict_map hΦ.measurable c.open_target.measurableSet,hΦ.map_eq]
  have hp : AEMeasurable c.symm (ν.map Φ) := by
    rw [hν]
    exact c.continuousOn_symm.aemeasurable c.open_target.measurableSet
  have hw : AEMeasurable w (ν.map Φ) := by
    rw [hν]
    exact ((HodgeVolume.factor_smooth g hc).continuousOn.aemeasurable
      c.open_target.measurableSet).ennreal_ofReal
  refine ⟨hp.comp_aemeasurable hΦ.measurable.aemeasurable,
    hw.comp_aemeasurable hΦ.measurable.aemeasurable,?_⟩
  rw [HodgeVolume.IsVolume.restrict_eq (g := g) (μ := HodgeVolume.dV g)
    (HodgeVolume.dV_spec g) hc,HodgeVolume.patch,HodgeVolume.weighted,
    restrict_withDensity c.open_target.measurableSet]
  change (τ.withDensity w).map c.symm = (ν.withDensity (w ∘ Φ)).map (c.symm ∘ Φ)
  have hp' := hp.mono_ac (withDensity_absolutelyContinuous _ w)
  rw [map_density hΦ.measurable hw] at hp'
  rw [← hν,map_density hΦ.measurable hw,hp'.map_map_of_aemeasurable hΦ.measurable.aemeasurable]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    {Ω : Set X} (P : ANNS.EmbeddedBoundary.Patch E Ω n) (ρ : X → ℝ≥0∞)

theorem coord_aemeasurable (hz : ∀ x, ρ x ≠ 0 ↔ x ∈ Ω ∩ P.ambient) :
    AEMeasurable P.coord ((HodgeVolume.dV g).withDensity ρ) := by
  have he : (HodgeVolume.dV g).withDensity ρ =
      ((HodgeVolume.dV g).restrict P.ambient).withDensity ρ := by
    rw [← withDensity_indicator P.open_ambient.measurableSet]
    apply withDensity_congr_ae
    filter_upwards with x
    by_cases h : x ∈ P.ambient
    · exact (indicator_of_mem h _).symm
    · rw [indicator_of_notMem h]
      by_contra hn
      exact h ((hz x).mp hn).2
  rw [he]
  exact (P.inverse_smooth.continuousOn.aemeasurable P.open_ambient.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

def footprint := Φ ⁻¹' (c '' (Ω ∩ P.ambient))

include hc hΦ in
/-- The scalar change of variables on a patch follows from the real Jacobian
in any containing holomorphic chart. The ANNS patch maps supply injectivity
and the exact image of the integration domain. -/
theorem patch_change (hΩ : IsClosed Ω) (cover : Ω ∩ P.ambient ⊆ c.source)
    (hρ : Measurable ρ) (hz : ∀ x, ρ x ≠ 0 ↔ x ∈ Ω ∩ P.ambient)
    (L : Model n → Model n →L[ℝ] Model n)
    (hd : ∀ z ∈ footprint c Φ P,
      HasFDerivWithinAt (P.coord ∘ chart c Φ) (L z) (footprint c Φ P) z)
    (hj : ∀ z ∈ footprint c Φ P,
      factor g c Φ z * ρ (chart c Φ z) = ENNReal.ofReal |(L z).det|) :
    ((HodgeVolume.dV g).withDensity ρ).map P.coord = volume.restrict P.slice := by
  obtain ⟨hp,hw,hv⟩ := patch_volume g c hc Φ hΦ
  have hσ := coord_aemeasurable g P ρ hz
  have ht : MeasurableSet (footprint c Φ P) := hΦ.measurable
    (HodgeVolume.measurable_image c (hΩ.measurableSet.inter P.open_ambient.measurableSet) cover)
  have hs : footprint c Φ P ⊆ Φ ⁻¹' c.target := by
    rintro z ⟨x,hx,he⟩
    change Φ z ∈ c.target
    rw [← he]
    exact c.map_source (cover hx)
  have hm : MapsTo (chart c Φ) (footprint c Φ P) (Ω ∩ P.ambient) := by
    rintro z ⟨x,hx,he⟩
    change c.symm (Φ z) ∈ _
    rwa [← he,c.left_inv (cover hx)]
  refine Face.jacobian _ c.open_source.measurableSet _ hp _ hw hv ρ hρ
    ?_ P.coord hσ ht hs L hd ?_ hj ?_ P.slice ?_
  · filter_upwards with x hx
    by_contra hn
    exact hx (cover ((hz x).mp hn))
  · intro x hx y hy h
    apply Φ.injective
    apply c.symm.injOn (hs hx) (hs hy)
    exact P.param_coord.injOn (hm hx) (hm hy) h
  · filter_upwards [ae_restrict_mem (hΦ.measurable c.open_target.measurableSet)] with x hx h
    by_contra hn
    exact h ⟨chart c Φ x,(hz _).mp hn,c.right_inv hx⟩
  · suffices he : (P.coord ∘ chart c Φ) '' (footprint c Φ P) = P.slice by rw [he]
    apply Subset.antisymm
    · rintro _ ⟨z,hz',rfl⟩
      exact P.inverse_maps (hm hz')
    · intro z hz'
      have hu := P.maps hz'
      refine ⟨Φ.symm (c (P.param z)),⟨P.param z,hu,(Φ.apply_symm_apply _).symm⟩,?_⟩
      rw [Function.comp_apply,chart,Function.comp_apply,Φ.apply_symm_apply,
        c.left_inv (cover hu),P.coord_param hz']

end
end KT3.SerreTube.Bulk

#print axioms KT3.SerreTube.Bulk.patch_volume
#print axioms KT3.SerreTube.Bulk.coord_aemeasurable
#print axioms KT3.SerreTube.Bulk.patch_change
