import DPFlag
import ANNS.ChapterIII.PureKodairaVanishing
import ANNS.ChapterIII.CanonicalSheaf

/-! # §5. Vanishing of H¹ of the structure sheaf downstairs

Kodaira vanishing for the positive anticanonical bundle gives the
degree-zero boundary of the flag induction upon transport through
the comparison for blowing up a point.
-/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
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

namespace KT3.CI.DP
noncomputable section

open HolBundle.Presentation.Hodge
open Tangent

variable {X : TopCat.{0}} {A : Atlas X} {k : ℕ} (b : A.Pure k)

def cancel_canonical : (Line.trivial A).sheaf ≅
    (canonicalTwist b (Line.dual (canonical b))).sheaf := by
  let K := canonical b
  have h : Isomorphic (Line.trivial A) (Line.tensor K (Line.dual K)) :=
    (Line.eq_iff _ _).mp (by rw [Line.zero,Line.tensor_class,Line.dual_class,add_neg_cancel])
  let e := Classical.choice ((isomorphic_iff _ _).mp h)
  exact e ≪≫ (Presentation.Tensor.iso K.data (Line.dual K).data).symm ≪≫
    (Modules.tensor (Line.dual K).sheaf).mapIso (canonicalIso b) ≪≫
    omegaTensor b k (Line.dual K)

theorem anticanonical_vanish [CompactSpace X] [T2Space X]
    (h : (Line.dual (canonical b)).data.Metric) (hp : h.IsPositive) :
    Subsingleton (Serre.Group A (Line.trivial A).sheaf 1) := by
  have hz := ModuleCat.isZero_iff_subsingleton.mp
    (theorem_2_119_pure b (Line.dual (canonical b)) h hp 1 (Nat.zero_lt_succ 0))
  constructor
  intro u v
  apply (Serre.Group.change (A := A) 1 (cancel_canonical b)).injective
  exact hz.elim _ _

/-- A compact manifold with positive anticanonical metric, and the
    structure-sheaf comparison for its blow-up. -/
structure BlowupInput (S : Stage) (k : ℕ) where
  V : TopCat.{0}
  compact : CompactSpace V
  t2 : T2Space V
  B : Atlas V
  dim : B.Pure k
  h : (Line.dual (canonical dim)).data.Metric
  positive : h.IsPositive
  comparison : Serre.Group B (Line.trivial B).sheaf 1 ≃ₗ[ℂ]
    Serre.Group S.A (Line.trivial S.A).sheaf 1

theorem BlowupInput.vanish {S : Stage} (D : BlowupInput S k) : Subsingleton (S.H1 0) := by
  let := D.compact
  let := D.t2
  have hz := anticanonical_vanish D.dim D.h D.positive
  constructor
  intro u v
  apply D.comparison.symm.injective
  exact hz.elim _ _

end
end KT3.CI.DP

#print axioms KT3.CI.DP.cancel_canonical
#print axioms KT3.CI.DP.anticanonical_vanish
#print axioms KT3.CI.DP.BlowupInput.vanish
