import FacePullback

/-! # Change of parameters for an oriented face

The chart data consist of scalar Jacobian densities, a statement about
the transported Lebesgue measure, and transformations of the tangent
frames. There is no integral identity on differential forms in the data.
-/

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

namespace Face
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {Ω : Set X}
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial X (Fin 1 → ℂ)))
    (P : EmbeddedBoundary.Patch E Ω n)

variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
    (j : Z → C.Index) (y : Z → E) (v : Z → Fin n → E)
    (w : C^∞⟮𝓘(ℝ,E),X;𝓘(ℝ),ℝ⟯)

def eval (f : SmoothForms (m := n) C) (p : Z) : ℂ :=
  coordinate (C.chart (j p)) (scalarForm C f) (y p) (v p)

/-- The zero of the Jacobian outside a face accounts for the restriction
to its footprint in Z. The minus in det comes from the outward orientation
in ANNS's half-space coordinates. -/
structure Transport where
  σ : Z → Space n
  ρ : Z → ℝ≥0∞
  measurable : Measurable ρ
  finite : ∀ᵐ p ∂μ, ρ p < ⊤
  aemeasurable : AEMeasurable σ (μ.withDensity ρ)
  measure : (μ.withDensity ρ).map σ = volume.restrict (domain P)
  zero : ∀ᵐ p ∂μ, ρ p = 0 → w ((C.chart (j p)).symm (y p)) = 0
  frames : ∀ᵐ p ∂μ, ρ p ≠ 0 →
    σ p ∈ domain P ∧ y p ∈ (C.chart (j p)).target ∧
    param P (σ p) = (C.chart (j p)).symm (y p) ∧
    ∃ L : Space n →ₗ[ℝ] Space n, L.det = -P.sign * (ρ p).toReal ∧
      ∀ k, v p k = fderiv ℝ (C.chart (j p) ∘ param P) (σ p) (L (Pi.basisFun ℝ (Fin n) k))

theorem weighted (f : SmoothForms (m := n) C) (z : Space n) :
    value C P (weight C w f) z = w (param P z) • value C P f z := by
  unfold value pullback
  rw [weight_scalar]
  rfl

variable {C P μ j y v w} (D : Transport C P μ j y v w)

include D in
theorem Transport.pointwise (f : SmoothForms (m := n) C) :
    (fun p => P.sign • (-((D.ρ p).toReal • value C P (weight C w f) (D.σ p)))) =ᵐ[μ]
      fun p => w ((C.chart (j p)).symm (y p)) • eval C j y v f p := by
  filter_upwards [D.zero,D.frames] with p hz h
  by_cases hρ : D.ρ p = 0
  · simp only [hz hρ,hρ,ENNReal.toReal_zero,zero_smul,neg_zero,smul_zero]
  obtain ⟨hs,hy,he,L,hL,hv⟩ := h hρ
  have hj : param P (D.σ p) ∈ (C.chart (j p)).source :=
    he.symm ▸ (C.chart (j p)).map_target hy
  have hv' : eval C j y v f p = L.det • value C P f (D.σ p) := by
    have ha := substitution C P f (j p) (D.σ p) hs hj L
    rw [he,(C.chart (j p)).right_inv hy] at ha
    exact (congrArg (coordinate (C.chart (j p)) (scalarForm C f) (y p)) (funext hv)).trans ha
  rw [weighted,he,hv',hL,← neg_smul,← mul_smul,smul_comm (w _) (-P.sign * _),mul_neg,neg_mul]

variable [CompactSpace X]
include D in
theorem Transport.change (f : SmoothForms (m := n) C)
    (hΩ : IsClosed Ω) (hw : tsupport w ⊆ P.ambient) :
    Integrable (fun p => w ((C.chart (j p)).symm (y p)) • eval C j y v f p) μ ∧
    P.trace C (weight C w f) =
      ∫ p, w ((C.chart (j p)).symm (y p)) • eval C j y v f p ∂μ := by
  let g := value C P (weight C w f)
  have hg : Integrable g ((μ.withDensity D.ρ).map D.σ) := by
    rw [D.measure]
    exact integrable C P _ hΩ ⟨tsupport w,by exact isClosed_tsupport w |>.isCompact⟩
      hw (weight_supported C w f)
  have hi : Integrable (fun p => (D.ρ p).toReal • g (D.σ p)) μ :=
    (integrable_withDensity_iff_integrable_smul' D.measurable D.finite).mp
      (hg.comp_aemeasurable D.aemeasurable)
  refine ⟨?_,?_⟩
  · refine Integrable.congr ?_ (D.pointwise f)
    simp only [Complex.real_smul]
    simpa only [Complex.real_smul,Pi.neg_apply] using hi.neg.const_mul (P.sign : ℂ)
  refine Eq.trans ?_ (integral_congr_ae (D.pointwise f))
  rw [trace, ← D.measure, integral_map D.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ D.measurable.aemeasurable D.finite,
    integral_smul, integral_neg]

end Face
end
end KT3.SerreTube

#print axioms KT3.SerreTube.Face.Transport.pointwise
#print axioms KT3.SerreTube.Face.Transport.change
