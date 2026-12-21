import LocalGramWeight

/-! # Reconstructing the mixed form from chart coefficients in any bidegree -/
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
    (j : C.Index) {p' q' t : ℕ}
    (σ : Slot (T.chart j).dim s p' q' ≃ Fin t)

open ANNS.Hodge ANNS.EllipticLocal ANNS.CoordinatePDE
open scoped ComplexOrder


theorem fields_read (u : D.Global p' q') {x : X} (hx : x ∈ (C.chart j).source) :
    values (L.asMixed ⊤ p' q' (D.readForm p' q' u)) ⟨T.chart j,le_top⟩
      ⟨_,(T.chart j).to_domain ((T.source _ _).mp hx)⟩ =
    FormBlocks.write σ (T.fields D j σ u (C.chart j x)) := by
  funext i
  have hh := (T.source _ _).mp hx
  have e := point_formula (T.chart j) p' q'
    (restrictTo (T.chart j) p' q' (D.readForm p' q' u)) hh i
  rw [reconstruct,Form.point_restrict _ _ _ hh hh,Form.point_eq _ _ le_top hh] at e
  refine e.trans ?_
  change _ = vector (fun l => T.fields D j σ u (C.chart j x) (σ l)) i
  simp only [vector,Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,
    DisplayProbe.unit,Pi.single_apply,smul_ite,smul_zero,← Finset.ite_sum_zero,
    Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun K _ => ?_
  have he := T.fields_apply D j σ u ((C.chart j).map_source hx) (i,J,K)
  rw [T.read j _ hx] at he
  rw [he]

theorem gram_point (u v : D.Global p' q') {y : Chart n} (hy : y ∈ (C.chart j).target) :
    gramPair ((T.gramWeight g h j σ).mat y) (T.fields D j σ v y) (T.fields D j σ u y) =
    (factor g (T.chart j).e (T.realCoord j y) : ℂ) *
      Hodge.point g h (L.asMixed ⊤ p' q' (D.readForm p' q' u))
        (L.asMixed ⊤ p' q' (D.readForm p' q' v)) ((C.chart j).symm y) := by
  have hx := (C.chart j).map_target hy
  have e := T.read j _ hx
  rw [(C.chart j).right_inv hy] at e
  rw [point_chart g h _ _ ⟨T.chart j,le_top⟩ ((T.source _ _).mp hx),pointPair,
    T.fields_read D j σ u hx,T.fields_read D j σ v hx,(C.chart j).right_inv hy]
  simp only [gramWeight,FormBlocks.block_pair,e]
  rfl

theorem gram_zero (u v : D.Global p' q') (hu : T.supported D j u)
    {x : X} (hx : x ∉ (C.chart j).source) :
    Hodge.point g h (L.asMixed ⊤ p' q' (D.readForm p' q' u))
      (L.asMixed ⊤ p' q' (D.readForm p' q' v)) x = 0 := by
  obtain ⟨K,_,hk,hzero⟩ := hu
  obtain ⟨c,hc⟩ := L.displays_cover x
  have hz : values (L.asMixed ⊤ p' q' (D.readForm p' q' u))
      ⟨c,le_top⟩ ⟨_,c.to_domain hc⟩ = 0 := by
    funext i
    have hh := hzero c x hc (fun hm => hx ((T.source _ _).mpr (hk hm))) i
    rw [Form.point_eq _ _ le_top hc] at hh
    exact hh
  rw [point_chart g h _ _ ⟨c,le_top⟩ hc,pointPair,hz]
  change entry g h ⟨c,le_top⟩ (c.e x) 0
    (values (L.asMixed ⊤ p' q' (D.readForm p' q' v)) ⟨c,le_top⟩ ⟨_,c.to_domain hc⟩) = 0
  rw [map_zero]
  rfl

end
end KT3.SobolevFrames
#print axioms KT3.SobolevFrames.fields_read
#print axioms KT3.SobolevFrames.gram_point
#print axioms KT3.SobolevFrames.gram_zero
