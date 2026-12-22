import DPKPBalance

/-! # Alternating sum in the restriction sequence -/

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

variable (h₁ : ∀ q, Scalar.finite R.scalar (co S.X₁ q))
    (h₂ : ∀ q, Scalar.finite R.scalar (co S.X₂ q))
    (h₃ : ∀ q, Scalar.finite R.scalar (co S.X₃ q))

def total (M : CurveIndex.Mod R) (n : ℕ) : ℤ :=
  ∑ q ∈ Finset.range (n+1), (-1 : ℤ)^q * size M q

include hs h₁ h₂ h₃

theorem partial_sum (n : ℕ) : total S.X₁ n + total S.X₃ n - total S.X₂ n =
    (-1 : ℤ)^n * entry hs (n+1) := by
  induction n with
  | zero =>
    have e := balance hs h₁ h₂ h₃ 0
    simpa [total,entry] using e
  | succ n ih =>
    have e := balance hs h₁ h₂ h₃ (n+1)
    have step (M : CurveIndex.Mod R) : total M (n+1) =
        total M n + (-1 : ℤ)^(n+1) * size M (n+1) := Finset.sum_range_succ _ _
    rw [step,step,step,pow_succ]
    linear_combination ih - (-1 : ℤ)^n * e

theorem total_eq (n : ℕ) (hz : Scalar.dim R.scalar (co S.X₃ (n+1)) = 0) :
    total S.X₂ (n+1) - total S.X₁ (n+1) = total S.X₃ n := by
  have h := partial_sum hs h₁ h₂ h₃ (n+1)
  rw [entry,at_end _ hz (h₃ _),mul_zero] at h
  have e : total S.X₃ (n+1) = total S.X₃ n := by
    rw [total,Finset.sum_range_succ,size,hz,Nat.cast_zero,mul_zero,add_zero]
    rfl
  omega

end Sequence

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.Sequence.partial_sum
#print axioms KT3.CI.DP.Hilbert.Sequence.total_eq
