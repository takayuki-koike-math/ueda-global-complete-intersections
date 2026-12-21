import LocalGramBlock
import SobolevMatchFrames
import SobolevFormsExtend
import TwistedSymbols

/-! # Positive smooth local weights for the three Dolbeault degrees -/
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
    (g : Fundamental.Metric b) (h : L.Metric)
    (j : C.Index) {p' q' t : ℕ}
    (σ : Slot (T.chart j).dim s p' q' ≃ Fin t)

open ANNS.Hodge ANNS.EllipticLocal ANNS.CoordinatePDE
open scoped ComplexOrder


def gramWeight : FlatLocal.Weight (C.chart j).target t where
  mat y := FormBlocks.block (FormBlocks.write σ) (entry g h ⟨T.chart j,le_top⟩ (T.realCoord j y))
    (factor g (T.chart j).e (T.realCoord j y))
  smooth a b := by
    have hd := (factor_smooth g (T.chart j).admitted).comp (T.realCoord j).contDiff.contDiffOn
      (show MapsTo (T.realCoord j) (C.chart j).target (T.chart j).e.target from
        fun _ hy => (T.forward j hy).1)
    have he := (entry_smooth g h ⟨T.chart j,le_top⟩
      (FormBlocks.write σ (Pi.basisFun ℂ (Fin t) a))
      (FormBlocks.write σ (Pi.basisFun ℂ (Fin t) b))).comp
        (T.realCoord j).contDiff.contDiffOn (T.forward j)
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hd).mul
      (Complex.conjCLE.contDiff.comp_contDiffOn he)
  positive y hy v hv := by
    rw [FormBlocks.block_pair,Complex.re_ofReal_mul]
    have hz := T.forward j hy
    have hn := (map_ne_zero_iff _ (FormBlocks.write_injective σ)).mpr hv
    exact mul_pos (factor_pos g (T.chart j).admitted hz.1)
      (Complex.lt_def.mp (fiber_pos (((T.chart j).baseMetric g).pos _ hz)
        (h.eval_posDef (T.chart j) ⟨_,hz⟩) hn)).1

end
end KT3.SobolevFrames
#print axioms KT3.SobolevFrames.gramWeight
