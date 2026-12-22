import DPKPRank

/-! # Long exact sequence for the calculation of the section dimension -/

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

namespace KT3.CI.DP.Hilbert
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open Tangent AnalyticGeometry KodairaEmbedding

open CategoryTheory.Limits CurveIndex OrderedCech OrderedCech.Comparison
attribute [local instance] ANNS.ChapterII.sections_additive


namespace Sequence
variable {R : LocRingSpC} {S : ShortComplex (CurveIndex.Mod R)} (hs : S.ShortExact)

abbrev co (M : CurveIndex.Mod R) (q : ℕ) := ((CurveIndex.sections R).rightDerived q).obj M
def size (M : CurveIndex.Mod R) (q : ℕ) : ℤ := Scalar.dim R.scalar (co M q)

def entry : ℕ → ℤ
  | 0 => 0
  | q+1 => rank R.scalar (derivedBoundary (CurveIndex.sections R) hs q)

include hs in
theorem mono_first : Mono (((CurveIndex.sections R).rightDerived 0).map S.f) := by
  have h := (proposition_3_47_iii_zero (CurveIndex.sections R) hs).1
  let a := (CurveIndex.sections R).toRightDerivedZero
  have he : ((CurveIndex.sections R).rightDerived 0).map S.f =
      inv (a.app _) ≫ (CurveIndex.sections R).map S.f ≫ a.app _ := by
    rw [a.naturality,IsIso.inv_hom_id_assoc]
  rw [he]
  infer_instance

variable (h₁ : ∀ q, Scalar.finite R.scalar (co S.X₁ q))
    (h₂ : ∀ q, Scalar.finite R.scalar (co S.X₂ q))
    (h₃ : ∀ q, Scalar.finite R.scalar (co S.X₃ q))

include h₁ h₂ h₃ in
theorem balance (q : ℕ) :
    size S.X₁ q + size S.X₃ q - size S.X₂ q = entry hs q + entry hs (q+1) := by
  have e := proposition_3_47_iii (CurveIndex.sections R) hs q
  have e₂ : size S.X₂ q = _ := at_middle _ e.1 (h₂ q)
  have e₃ : size S.X₃ q = _ := at_middle _ e.2.1 (h₃ q)
  have e₁ : size S.X₁ q = entry hs q + rank R.scalar (((CurveIndex.sections R).rightDerived q).map S.f) := by
    cases q with
    | zero => rw [entry,zero_add,at_start _ (mono_first hs)]; rfl
    | succ q => exact at_middle _ (proposition_3_47_iii (CurveIndex.sections R) hs q).2.2 (h₁ _)
  rw [e₁,e₂,e₃,entry]
  abel

end Sequence

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.Sequence.mono_first
#print axioms KT3.CI.DP.Hilbert.Sequence.balance
