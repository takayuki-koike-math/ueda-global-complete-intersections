import DPHilbertSections
import ANNS.ChapterIII.KodairaDirections

/-! # §2.2. Evaluation of a section and its first derivative in a specified direction -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent HolBundle
open Descent Descent.Frame AnalyticGeometry CurveIndex Cartier Cartier.Twist Principal
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext CurveIndex.carrierCompact
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open KodairaEmbedding HolBundle.Presentation

variable {T : Stage} {n : ℕ} (b : T.A.Pure (n+2)) (L : HolBundle.Object T.A 1)
    {p : T.X} {U : Opens T.X} (e : L.data.Frame U) (hu : p ∈ U) (v : H (n+2))

include hu in
private theorem jet_diff (u : Global L) :
    DifferentiableAt ℂ ((fun y => evalFrame L e y u) ∘ (b.coord p).symm) (b.coord p p) :=
  ((Atlas.good_iff (b.admitted p) (b.mem p)).mp (eval_good L e u hu)).differentiableAt

def jetMap : Global L →ₗ[ℂ] (ℂ × ℂ) where
  toFun u := (evalFrame L e p u,
    fderiv ℂ ((fun y => evalFrame L e y u) ∘ (b.coord p).symm) (b.coord p p) v)
  map_add' u w := by
    refine Prod.ext (map_add (evalFrame L e p) u w) ?_
    let f := fun z : Global L => (fun y => evalFrame L e y z) ∘ (b.coord p).symm
    have he : f (u+w) = f u + f w := funext fun _ => map_add _ _ _
    change fderiv ℂ (f (u+w)) (b.coord p p) v = _
    rw [he,((jet_diff b L e hu u).hasFDerivAt.add (jet_diff b L e hu w).hasFDerivAt).fderiv]
    rfl
  map_smul' c u := by
    refine Prod.ext (map_smul (evalFrame L e p) c u) ?_
    let f := fun z : Global L => (fun y => evalFrame L e y z) ∘ (b.coord p).symm
    have he : f (c • u) = c • f u := funext fun _ => map_smul _ _ _
    change fderiv ℂ (f (c • u)) (b.coord p p) v = _
    rw [he,((jet_diff b L e hu u).hasFDerivAt.const_smul c).fderiv]
    rfl

theorem jetMap_apply (u : Global L) :
    jetMap b L e hu v u = (evalFrame L e p u,
      fderiv ℂ ((fun y => evalFrame L e y u) ∘ (b.coord p).symm) (b.coord p p) v) := rfl

include hu in
private theorem jet_direction (h : Interpolates L)
    (a : Chart T.X) (ha : a = T.A.chart p) (w : H a.dim) (hw : w ≠ 0) :
    ∃ u : Global L, evalFrame L e p u = 0 ∧
      fderiv ℂ ((fun y => evalFrame L e y u) ∘ a.e.symm) (a.e p) w ≠ 0 := by
  subst a
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  obtain ⟨u,hu₀,hd⟩ := prescribe_direction w h e hu i
  let f := (fun y => evalFrame L e y u) ∘ (T.A.chart p).e.symm
  have hf : AnalyticAt ℂ f ((T.A.chart p).e p) := eval_good L e u hu
  have h' : HasFDerivAt f (fderiv ℂ f ((T.A.chart p).e p)) (lineAt T.A p w 0) := by
    rw [line_zero]
    exact hf.differentiableAt.hasFDerivAt
  refine ⟨u,hu₀,?_⟩
  exact ne_of_eq_of_ne ((h'.comp_hasDerivAt 0 (line_deriv T.A p w)).deriv.symm.trans hd) hi

/-- Interpolation prescribes the value at the point. A section vanishing there
adjusts the derivative along the chosen nonzero tangent direction. -/
theorem jetMap_onto (h : Interpolates L) (hv : v ≠ 0) :
    Function.Surjective (jetMap b L e hu v) := by
  obtain ⟨w,hw,hv'⟩ := jet_direction L e hu h _ (b.recenter p) v hv
  let J := jetMap b L e hu v
  have hw₀ : (J w).1 = 0 := hw
  have hw₁ : (J w).2 ≠ 0 := hv'
  rintro ⟨c,d⟩
  obtain ⟨t,ht⟩ := value_surj h e hu c
  rw [KodairaEmbedding.value_eq] at ht
  let u := L.data.fromSheaf ⊤ t
  have hu₀ : (J u).1 = c := ht
  refine ⟨u + ((d - (J u).2) / (J w).2) • w,?_⟩
  change J _ = _
  rw [map_add,map_smul]
  apply Prod.ext
  · simp [hu₀,hw₀]
  change (J u).2 + ((d - (J u).2) / (J w).2) * (J w).2 = d
  rw [div_mul_cancel₀ _ hw₁]
  abel

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.jetMap
#print axioms KT3.CI.DP.Hilbert.jetMap_apply
#print axioms KT3.CI.DP.Hilbert.jetMap_onto
