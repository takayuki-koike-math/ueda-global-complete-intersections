import FaceAtlas

/-! # Coordinate change on full-dimensional exterior patches

The Jacobian uses the orientation of the ANNS patch without the outward
normal sign occurring in its boundary. -/

namespace KT3.SerreTube
open Filter Topology MeasureTheory TopologicalSpace Bundle Set
open ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
open BoxFormStokes
open scoped ContDiff Manifold ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6500
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

namespace Bulk
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {Ω : Set X}
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial X (Fin 1 → ℂ)))
    (P : EmbeddedBoundary.Patch E Ω n)


variable [MeasurableSpace X] (μ : Measure X) (j : X → C.Index)
    (y : X → E) (v : X → Fin (n+1) → E)

structure Transport where
  ρ : X → ℝ≥0∞
  measurable : Measurable ρ
  finite : ∀ᵐ x ∂μ, ρ x < ⊤
  aemeasurable : AEMeasurable P.coord (μ.withDensity ρ)
  measure : (μ.withDensity ρ).map P.coord = volume.restrict P.slice
  support : ∀ᵐ x ∂μ, ρ x ≠ 0 ↔ x ∈ Ω ∩ P.ambient
  frames : ∀ᵐ x ∂μ, x ∈ Ω ∩ P.ambient →
    x ∈ (C.chart (j x)).source ∧ y x = C.chart (j x) x ∧
    ∃ L : Model n →ₗ[ℝ] Model n, L.det = P.sign * (ρ x).toReal ∧
      ∀ k, v x k = fderiv ℝ (C.chart (j x) ∘ P.param) (P.coord x)
        (L (Pi.basisFun ℝ (Fin (n+1)) k))

omit [MeasurableSpace X] in
theorem integrable (f : SmoothForms (m := n+1) C) (hΩ : IsClosed Ω)
    (K : Compacts X) (hs : (K : Set X) ⊆ P.ambient)
    (hf : f ∈ (C.formCover (Fin (n+1))).supported K) :
    IntegrableOn (P.value (scalarForm C f)) P.slice := by
  let L := (P.carrier hΩ K hs : Set (Model n))
  have hL : IsCompact L := (P.carrier hΩ K hs).isCompact
  have hc : ContinuousOn (P.value (scalarForm C f)) L := by
    have ha := (ContinuousAlternatingMap.apply ℝ (Model n) ℂ (frame n)).continuous.comp_continuousOn
      ((pullback_smooth C P.param (scalarForm C f) P.open_domain P.smooth
        (coordinate_smooth C f)).continuousOn.mono ((P.param_subset hs).trans inter_subset_left))
    exact (continuousOn_const (c := P.sign)).smul ha
  have hI : Integrable (L.indicator (P.value (scalarForm C f))) :=
    (integrable_indicator_iff hL.measurableSet).mpr (ContinuousOn.integrableOn_compact hL hc)
  apply hI.integrableOn.congr_fun _ P.measurable_slice
  intro z hz
  by_cases h : z ∈ L
  · exact indicator_of_mem h _
  rw [indicator_of_notMem h]
  exact (P.value_vanishes C f hf (fun he => h (P.mem_carrier hz he))).symm

omit [MeasurableSpace X] in
theorem change_basis (f : SmoothForms (m := n+1) C) (a : C.Index)
    (z : Model n) (hz : z ∈ P.domain) (hj : P.param z ∈ (C.chart a).source)
    (L : Model n →ₗ[ℝ] Model n) :
    coordinate (C.chart a) (scalarForm C f) (C.chart a (P.param z))
      (fun k => fderiv ℝ (C.chart a ∘ P.param) z (L (Pi.basisFun ℝ (Fin (n+1)) k))) =
    L.det • pullback P.param (scalarForm C f) z (frame n) := by
  have h := pullback_chart (C.chart a) (C.modelCover.chart_smooth a) P.param
    (scalarForm C f) hj ((P.smooth.mdifferentiableOn (by simp)).mdifferentiableAt
      (P.open_domain.mem_nhds hz))
  have he := OrientedTopForm.pullback_coefficient (Pi.basisFun ℝ (Fin (n+1)))
    (pullback P.param (scalarForm C f) z).toAlternatingMap L
  have hb : frame n = ⇑(Pi.basisFun ℝ (Fin (n+1))) :=
    funext fun i => (Pi.basisFun_apply ℝ _ i).symm
  rw [hb]
  exact (congrArg (fun w : (Model n) [⋀^Fin (n+1)]→L[ℝ] ℂ =>
    w (L ∘ (Pi.basisFun ℝ (Fin (n+1))))) h).symm.trans he

variable {C P μ j y v} (D : Transport C P μ j y v)
    (w : C^∞⟮𝓘(ℝ,E),X;𝓘(ℝ),ℝ⟯)

omit [MeasurableSpace X] in
theorem weighted (f : SmoothForms (m := n+1) C) (z : Model n) :
    P.value (scalarForm C (weight C w f)) z =
      w (P.param z) • P.value (scalarForm C f) z := by
  unfold Patch.value pullback
  rw [weight_scalar, smul_comm (w (P.param z)) P.sign]
  rfl

include D in
theorem Transport.pointwise (f : SmoothForms (m := n+1) C) (hw : tsupport w ⊆ P.ambient) :
    (fun x => (D.ρ x).toReal • P.value (scalarForm C (weight C w f)) (P.coord x)) =ᵐ[μ]
      Ω.indicator (fun x => w x • Face.eval C j y v f x) := by
  filter_upwards [D.support,D.frames] with x hx h
  rw [weighted]
  by_cases hz : D.ρ x = 0
  · rw [hz,ENNReal.toReal_zero,zero_smul]
    by_cases ho : x ∈ Ω
    · have hw' : w x = 0 := by
        by_contra hn
        exact hx.mpr ⟨ho,hw (subset_tsupport _ (show x ∈ Function.support w from hn))⟩ hz
      rw [indicator_of_mem ho,hw',zero_smul]
    · exact (indicator_of_notMem ho _).symm
  have ho := hx.mp hz
  obtain ⟨hj,hy,L,hL,hv⟩ := h ho
  have hp := P.param_coord ho
  have hC : P.param (P.coord x) ∈ (C.chart (j x)).source := by rwa [hp]
  have he : Face.eval C j y v f x = L.det •
      pullback P.param (scalarForm C f) (P.coord x) (frame n) := by
    have ha := change_basis C P f (j x) (P.coord x) (P.inverse_maps ho).1 hC L
    rw [hp,← hy] at ha
    exact (congrArg (coordinate (C.chart (j x)) (scalarForm C f) (y x)) (funext hv)).trans ha
  rw [hp,indicator_of_mem ho.1,he,hL,Patch.value,mul_smul,smul_comm (D.ρ x).toReal (w x),
    smul_comm (D.ρ x).toReal P.sign]

variable [CompactSpace X] [OpensMeasurableSpace X]

include D in
theorem Transport.change (f : SmoothForms (m := n+1) C) (hΩ : IsClosed Ω)
    (hw : tsupport w ⊆ P.ambient) :
    IntegrableOn (fun x => w x • Face.eval C j y v f x) Ω μ ∧
    P.integral C (weight C w f) = ∫ x in Ω, w x • Face.eval C j y v f x ∂μ := by
  let g := P.value (scalarForm C (weight C w f))
  have hg : Integrable g ((μ.withDensity D.ρ).map P.coord) := by
    rw [D.measure]
    exact integrable C P _ hΩ ⟨tsupport w,(isClosed_tsupport w).isCompact⟩
      hw (weight_supported C w f)
  have hi : Integrable (fun x => (D.ρ x).toReal • g (P.coord x)) μ :=
    (integrable_withDensity_iff_integrable_smul' D.measurable D.finite).mp
      (hg.comp_aemeasurable D.aemeasurable)
  rw [← integrable_indicator_iff hΩ.measurableSet, ← integral_indicator hΩ.measurableSet]
  refine ⟨hi.congr (D.pointwise w f hw),?_⟩
  refine Eq.trans ?_ (integral_congr_ae (D.pointwise w f hw))
  rw [Patch.integral,← D.measure,integral_map D.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ D.measurable.aemeasurable D.finite]

end Bulk
end
end KT3.SerreTube

#print axioms KT3.SerreTube.Bulk.integrable
#print axioms KT3.SerreTube.Bulk.change_basis
#print axioms KT3.SerreTube.Bulk.Transport.pointwise
#print axioms KT3.SerreTube.Bulk.Transport.change
