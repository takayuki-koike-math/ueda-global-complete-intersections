import DPKPScale
import DPHilbertPolynomial
import ANNS.ChapterIII.CurveRiemannRochFormula

/-! # §2.1. The first difference on the curve at the end of the auxiliary cuts -/

open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open AnalyticGeometry CurveIndex

theorem curve_step {T : Stage} [T2Space T.X] [SecondCountableTopology T.X]
    [CompactSpace T.X] [ConnectedSpace T.X] (b : T.A.Pure 1) (t : ℤ) :
    (euler T.A 1 (t • Line.cl T.L) : ℂ) -
      (euler T.A 1 ((t-1) • Line.cl T.L) : ℂ) = Degree.top (S:=T) b := by
  have h₀ (D : Picard.Classes T.A.object) : h T.A 0 D = hZero T.A.object D := by
    refine Quotient.inductionOn D ?_
    rintro ⟨M,m⟩
    exact (hZero_group (A := T.A) m).symm
  have rr (D : Picard.Classes T.A.object) :
      euler T.A 1 D = algebraicDegree b D + 1 - genus T.A := by
    rw [euler,Finset.sum_range_succ,Finset.sum_range_one,pow_zero,one_mul,
      pow_one,neg_one_mul,← sub_eq_add_neg,dual b 1 0 rfl,h₀,h₀]
    exact riemann_roch b D
  rw [Degree.curve,← Int.cast_sub,rr,rr,sub_sub_sub_cancel_right,
    add_sub_add_right_eq_sub,← map_sub,sub_smul,one_smul,sub_sub_cancel]

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.curve_step
