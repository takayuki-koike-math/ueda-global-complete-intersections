import ExteriorCharts
import ANNS.ChapterI.OrientedTopFormIntegral

/-! # Actual face integrands of an ANNS embedded boundary

The supporting compact set of each partition summand remains compact
on the parameter face. We also compute the change of its evaluation
under a linear map on the parameter frame. -/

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

abbrev Space (n : ℕ) := Fin n → ℝ

def domain : Set (Space n) := {z | Patch.face z ∈ P.domain}

def param : Space n → X := P.param ∘ Patch.face

def value (f : SmoothForms (m := n) C) (z : Space n) : ℂ :=
  pullback (param P) (scalarForm C f) z (Pi.basisFun ℝ (Fin n))

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem edge_open : IsOpen (domain P) :=
  P.open_domain.preimage (faceMap_smooth n 0 0).continuous

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem edge_smooth : ContMDiffOn 𝓘(ℝ,Space n) 𝓘(ℝ,E) ∞ (param P) (domain P) :=
  P.smooth.comp (contMDiff_iff_contDiff.mpr (faceMap_smooth n 0 0)).contMDiffOn
    (fun _ h => h)

theorem trace (f : SmoothForms (m := n) C) :
    P.trace C f = P.sign • (-(∫ z in domain P, value C P f z)) := by
  have hb : (⇑(Pi.basisFun ℝ (Fin n))) = fun j => Pi.single j 1 :=
    funext (Pi.basisFun_apply ℝ (Fin n))
  simp only [value,hb]
  rfl

theorem integrable (f : SmoothForms (m := n) C) (hΩ : IsClosed Ω)
    (K : Compacts X) (hs : (K : Set X) ⊆ P.ambient)
    (hf : f ∈ (C.formCover (Fin n)).supported K) :
    IntegrableOn (value C P f) (domain P) := by
  let U := (P.carrier hΩ K hs : Set (Model n))
  let L := (Patch.face : Space n → Model n) ⁻¹' U
  have hs' : L ⊆ domain P := fun _ h => (P.param_subset hs h).1
  have hclosed : IsClosedEmbedding (Patch.face : Space n → Model n) := by
    let tail : Model n → Space n := fun y j => y j.succ
    have h : Function.LeftInverse tail Patch.face := fun _ => rfl
    exact h.isClosedEmbedding (continuous_pi fun j => continuous_apply j.succ)
      (faceMap_smooth n 0 0).continuous
  have hL : IsCompact L :=
    hclosed.isProperMap.isCompact_preimage (P.carrier hΩ K hs).isCompact
  have hc : ContinuousOn (value C P f) L :=
    (ContinuousAlternatingMap.apply ℝ (Space n) ℂ (Pi.basisFun ℝ (Fin n))).continuous.comp_continuousOn
      ((pullback_smooth C (param P) (scalarForm C f) (edge_open P) (edge_smooth P)
        (coordinate_smooth C f)).continuousOn.mono hs')
  have hI : Integrable (L.indicator (value C P f)) :=
    (integrable_indicator_iff hL.measurableSet).mpr (ContinuousOn.integrableOn_compact hL hc)
  apply hI.integrableOn.congr_fun _ (edge_open P).measurableSet
  intro z hz
  by_cases h : z ∈ L
  · exact indicator_of_mem h _
  rw [indicator_of_notMem h]
  have hk : param P z ∉ K := fun he => h (P.mem_carrier (P.face_mem hz) he)
  unfold value pullback
  rw [scalar_zero C f hf hk]
  rfl

/-- Linear frame substitution, including the sign of the determinant. -/
theorem substitution (f : SmoothForms (m := n) C) (j : C.Index)
    (z : Space n) (hz : z ∈ domain P) (hj : param P z ∈ (C.chart j).source)
    (L : Space n →ₗ[ℝ] Space n) :
    coordinate (C.chart j) (scalarForm C f) (C.chart j (param P z))
      (fun k => fderiv ℝ (C.chart j ∘ param P) z (L (Pi.basisFun ℝ (Fin n) k))) =
    L.det • value C P f z := by
  have h := pullback_chart (C.chart j) (C.modelCover.chart_smooth j) (param P)
    (scalarForm C f) hj (((edge_smooth P).mdifferentiableOn (by simp)).mdifferentiableAt
      ((edge_open P).mem_nhds hz))
  have he := OrientedTopForm.pullback_coefficient (Pi.basisFun ℝ (Fin n))
    (pullback (param P) (scalarForm C f) z).toAlternatingMap L
  exact (congrArg (fun w : (Space n) [⋀^Fin n]→L[ℝ] ℂ => w (L ∘ (Pi.basisFun ℝ (Fin n)))) h).symm.trans he

end Face
end
end KT3.SerreTube

#print axioms KT3.SerreTube.Face.integrable
#print axioms KT3.SerreTube.Face.substitution
