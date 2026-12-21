import ANNS.ChapterI.EllipticMetricBlocks
import ANNS.ChapterIII.HermitianVolumeIntegral

/-! # Hermitian volume in real Sobolev coordinates

The chart factor of Chapter III gives a smooth positive density for Chapter I.
The integral identity allows arbitrary measurable integrands and subcharts.
-/
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.SmoothBundle ANNS.SmoothBundle.CoordinateCover Bundle MeasureTheory Set
open ComplexTangent HodgeVolume
open scoped ContDiff Manifold ComplexConjugate
namespace KT3.SobolevMatch
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6500
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 230000

variable {X : Type} [TopologicalSpace X] {n m r : ℕ} [ChartedSpace (Fin n → ℝ) X]
    {B : X → Type} [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    {A : Atlas X} (b : A.Pure m)

/-- The Sobolev coordinates become complex charts after identifying the real
model with the complex model by a volume preserving real linear isomorphism. -/
structure Realization (b : A.Pure m) where
  dim : C.Index → ℕ
  chart : ∀ j, OpenPartialHomeomorph X (H (dim j))
  hol : ∀ j, A.Admits ⟨_,chart j⟩
  sub : ∀ j, (C.chart j).source ⊆ (chart j).source
  Φ : ∀ j, (Fin n → ℝ) ≃L[ℝ] H (dim j)
  preserves : ∀ j, MeasurePreserving (Φ j) volume volume
  read : ∀ j x, x ∈ (C.chart j).source → Φ j (C.chart j x) = chart j x

namespace Realization
variable {C b} (R : Realization C b) (gx : Fundamental.Metric b)

omit [∀ x, NormedSpace ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem maps (j : C.Index) :
    MapsTo (R.Φ j) (C.chart j).target (R.chart j).target := by
  intro y hy
  have h := (C.chart j).map_target hy
  have e := R.read j _ h
  rw [(C.chart j).right_inv hy] at e
  rw [e]
  exact (R.chart j).map_source (R.sub j h)

omit [∀ x, NormedSpace ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem inverse (j : C.Index) {y : Fin n → ℝ} (hy : y ∈ (C.chart j).target) :
    (R.chart j).symm (R.Φ j y) = (C.chart j).symm y := by
  have h := (C.chart j).map_target hy
  have e := R.read j _ h
  rw [(C.chart j).right_inv hy] at e
  rw [e,(R.chart j).left_inv (R.sub j h)]

omit [∀ x, NormedSpace ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem factor_comp (j : C.Index) :
    ContDiffOn ℝ ∞ (fun y => factor gx (R.chart j) (R.Φ j y)) (C.chart j).target :=
  (factor_smooth gx (R.hol j)).comp (R.Φ j).contDiff.contDiffOn (R.maps j)

def density : C.PositiveChartDensity where
  density j y := factor gx (R.chart j) (R.Φ j y)
  continuous j := (R.factor_comp gx j).continuousOn
  positive j _ hy := factor_pos gx (R.hol j) (R.maps j hy)

omit [∀ x, NormedSpace ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem smooth : C.SmoothDensity (R.density gx) := R.factor_comp gx

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

omit [∀ x, NormedSpace ℂ (B x)] [VectorBundle ℂ (Fin r → ℂ) B] in
theorem integrate (j : C.Index) {S : Set X} (hs : MeasurableSet S)
    (he : S ⊆ (C.chart j).source) {f : X → ℂ} (hf : StronglyMeasurable f) :
    ∫ x in S, f x ∂dV gx =
    ∫ y in C.chart j '' S, ((R.density gx).density j y : ℂ) * f ((C.chart j).symm y) := by
  have hS : S ⊆ (R.chart j).source := he.trans (R.sub j)
  have him : R.chart j '' S = R.Φ j '' (C.chart j '' S) := by
    rw [image_image]
    exact Set.image_congr fun x hx => (R.read j x (he hx)).symm
  have hm : MeasurableEmbedding (R.Φ j) := (R.Φ j).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hmeas : MeasurableSet (C.chart j '' S) := by
    have hs' := HodgeVolume.measurable_image (R.chart j) hs hS
    rw [him,hm.measurableSet_image] at hs'
    exact hs'
  rw [integral_subset gx (R.hol j) hs hS hf,
    ← (R.chart j).image_eq_target_inter_inv_preimage hS,him,
    (R.preserves j).setIntegral_image_emb hm]
  apply setIntegral_congr_fun hmeas
  intro y hy
  dsimp only
  rw [R.inverse j (((C.chart j).mapsTo.mono_left he).image_subset hy)]
  rfl

end Realization
end
end KT3.SobolevMatch
#print axioms KT3.SobolevMatch.Realization.smooth
#print axioms KT3.SobolevMatch.Realization.integrate
