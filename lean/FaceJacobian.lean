import FaceMeasure
import ANNS.ChapterI.CoordinateMeasureChange
import ANNS.ChapterIII.HermitianMeasureChange

/-! # Euclidean Jacobians for the scalar transport on a tube face -/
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

/-- A Euclidean expression for the scalar transport needed in Face.Transport.
V is the footprint of a single chart. S is its parameter domain. The angular
seam can be discarded up to a null set in the image. -/
theorem jacobian {Z : Type} [MeasurableSpace Z] (μ : Measure Z) {n : ℕ}
    {V : Set Z} (hv : MeasurableSet V)
    {S : Set (Space n)}
    (p : Space n → Z) (hp : AEMeasurable p (volume.restrict S))
    (w : Space n → ℝ≥0∞) (hw : AEMeasurable w (volume.restrict S))
    (hpatch : μ.restrict V = ((volume.restrict S).withDensity w).map p)
    (ρ : Z → ℝ≥0∞) (hρ : Measurable ρ) (hz : ∀ᵐ z ∂μ, z ∉ V → ρ z = 0)
    (σ : Z → Space n) (hσ : AEMeasurable σ (μ.withDensity ρ))
    {T : Set (Space n)} (ht : MeasurableSet T) (hts : T ⊆ S)
    (L : Space n → Space n →L[ℝ] Space n)
    (hd : ∀ x ∈ T, HasFDerivWithinAt (σ ∘ p) (L x) T x)
    (hi : InjOn (σ ∘ p) T)
    (hj : ∀ x ∈ T, w x * ρ (p x) = ENNReal.ofReal |(L x).det|)
    (ho : ∀ᵐ x ∂volume.restrict S, x ∉ T → ρ (p x) = 0)
    (U : Set (Space n)) (hr : (σ ∘ p) '' T =ᵐ[volume] U) :
    (μ.withDensity ρ).map σ = volume.restrict U := by
  have he : μ.withDensity ρ = (μ.restrict V).withDensity ρ := by
    rw [← withDensity_indicator hv]
    apply withDensity_congr_ae
    filter_upwards [hz] with x hx
    by_cases h : x ∈ V
    · exact (indicator_of_mem h _).symm
    · exact (hx h).trans (indicator_of_notMem h _).symm
  rw [hpatch,HodgeVolume.map_weighted (hp.mono_ac (withDensity_absolutelyContinuous _ _)) hρ,
    ← withDensity_mul₀ hw (hρ.comp_aemeasurable hp)] at he
  have h₁ := hp.mono_ac (withDensity_absolutelyContinuous (volume.restrict S) (w * (ρ ∘ p)))
  rw [he] at hσ ⊢
  rw [hσ.map_map_of_aemeasurable h₁]
  have h₂ : (volume.restrict S).withDensity (w * (ρ ∘ p)) =
      (volume.restrict T).withDensity (fun z => ENNReal.ofReal |(L z).det|) := by
    rw [← inter_eq_self_of_subset_left hts, ← Measure.restrict_restrict ht,
      ← withDensity_indicator ht]
    apply withDensity_congr_ae
    filter_upwards [ho] with x hx
    by_cases h : x ∈ T
    · exact (hj x h).trans (indicator_of_mem h (fun z => ENNReal.ofReal |(L z).det|)).symm
    · simp only [Pi.mul_apply,Function.comp_apply,hx h,mul_zero,indicator_of_notMem h]
  rw [h₂,map_withDensity_abs_det_fderiv_eq_addHaar volume ht.nullMeasurableSet hd hi]
  exact Measure.restrict_congr_set hr


private theorem prod_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} (ν : Measure ℝ) [SFinite ν] {p : X → Y} (hp : AEMeasurable p μ) :
    (μ.map p).prod ν = (μ.prod ν).map (Prod.map p id) := by
  have h : Prod.map p (id : ℝ → ℝ) =ᵐ[μ.prod ν] Prod.map (hp.mk p) id := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp.ae_eq_mk] with z hz
    exact Prod.ext hz rfl
  rw [Measure.map_congr h,Measure.map_congr hp.ae_eq_mk,
    ← Measure.map_prod_map μ ν hp.measurable_mk measurable_id,Measure.map_id]

variable {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SigmaCompactSpace Y] {d m : ℕ} {A : Atlas Y} {b : A.Pure d}
    (g : Fundamental.Metric b) (c : OpenPartialHomeomorph Y (H m))
    (hc : A.Admits ⟨m,c⟩)

include hc in
/-- Chart formula for the product of the actual Hermitian volume with
angular measure. Its scalar multiplier is 2^m times the Hermitian determinant. -/
theorem product_patch (I : Set ℝ) :
    ((HodgeVolume.dV g).prod (volume.restrict I)).restrict (c.source ×ˢ univ) =
      ((volume.restrict (c.target ×ˢ I)).withDensity
        (fun z : H m × ℝ => ENNReal.ofReal (HodgeVolume.factor g c z.1))).map
        (Prod.map c.symm id) := by
  have hm := (HodgeVolume.factor_smooth g hc).continuousOn.aemeasurable
    (μ := volume) c.open_target.measurableSet
  have h := prod_withDensity₀ hm.ennreal_ofReal
    (aemeasurable_const (μ := volume.restrict I) (b := (1 : ℝ≥0∞)))
  have one : (volume.restrict I).withDensity (fun _ => (1:ℝ≥0∞)) = volume.restrict I :=
    withDensity_one
  simp only [one,mul_one] at h
  rw [← Measure.restrict_prod_eq_prod_univ,HodgeVolume.IsVolume.restrict_eq (g := g) (μ := HodgeVolume.dV g) (HodgeVolume.dV_spec g) hc,
    HodgeVolume.patch, prod_map _ (c.continuousOn_symm.aemeasurable c.open_target.measurableSet),
    HodgeVolume.weighted,restrict_withDensity c.open_target.measurableSet,h,Measure.prod_restrict]
  rfl

end
end KT3.SerreTube.Face

#print axioms KT3.SerreTube.Face.jacobian
#print axioms KT3.SerreTube.Face.product_patch
