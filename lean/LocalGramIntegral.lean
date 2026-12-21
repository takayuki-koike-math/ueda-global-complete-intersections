import LocalGramPoint

/-! # Hodge pairing in real chart coordinates against compactly supported tests -/
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.SmoothBundle ANNS.SmoothBundle.CoordinateCover Bundle MeasureTheory Set
open ComplexTangent HodgeVolume
open scoped ContDiff Manifold ComplexConjugate
namespace KT3.SobolevFrames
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

open HolBundle HolBundle.Presentation FormTopology Hodge Hodge.DisplayProbe
open Bidegree FiberHodge

variable {C b} {s : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H s) V)]
    {L : Presentation A V s} {p q : ℕ}
    (T : SobolevFrames C L p q)
    (D : Cover L) (g : Fundamental.Metric b) (h : L.Metric)
    (hΦ : ∀ j, MeasurePreserving (T.realCoord j) volume volume)
    (j : C.Index) {p' q' t : ℕ}
    (σ : Slot (T.chart j).dim s p' q' ≃ Fin t)

open ANNS.Hodge ANNS.EllipticLocal ANNS.CoordinatePDE
open scoped ComplexOrder


variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]

include hΦ in
theorem gramIntegral (u : D.Global p' q') (hu : T.supported D j u)
    (w : Chart n → Fiber t) (hw : System.CompactIn (C.chart j).target w)
    (he : EqOn (T.fields D j σ u) w (C.chart j).target) (v : D.Global p' q') :
    l2 g h (L.asMixed ⊤ p' q' (D.readForm p' q' u))
      (L.asMixed ⊤ p' q' (D.readForm p' q' v)) =
    ∫ y, gramPair ((T.gramWeight g h j σ).mat y) (T.fields D j σ v y) (w y) := by
  have hz (x) (hx : x ∉ (C.chart j).source) := T.gram_zero D g h j u v hu hx
  have hzero (y) (hy : y ∉ (C.chart j).target) :
      gramPair ((T.gramWeight g h j σ).mat y) (T.fields D j σ v y) (w y) = 0 := by
    have hwy : w y = 0 := image_eq_zero_of_notMem_tsupport (fun hn => hy (hw.2 hn))
    rw [hwy,gramPair_zero]
  rw [l2,← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    (SobolevMatch.fromFrames b T hΦ).integrate g j (C.chart j).open_source.measurableSet
      (Set.Subset.rfl) (point_continuous g h _ _).stronglyMeasurable,
    (C.chart j).image_source_eq_target,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  refine setIntegral_congr_fun (C.chart j).open_target.measurableSet fun y hy => ?_
  rw [← he hy]
  exact (T.gram_point D g h j σ u v hy).symm

end
end KT3.SobolevFrames
#print axioms KT3.SobolevFrames.gramIntegral
