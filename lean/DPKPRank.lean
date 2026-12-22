import DPHilbertSections
import ANNS.ChapterIII.LineEulerJump

/-! # Degree-one calculation. Ranks in the long exact sequence of a cut -/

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

variable {S : Type} [Ring S] (c : ℂ →+* S) {A B C : ModuleCat.{0} S}

def rank (f : A ⟶ B) : ℤ :=
  let _ := Scalar.scalars c A
  let _ := Scalar.scalars c B
  (Module.finrank ℂ (LinearMap.range (Scalar.convert c f)) : ℤ)

theorem at_middle {f : A ⟶ B} {g : B ⟶ C} (h : ExactPair f g) (hb : Scalar.finite c B) :
    (Scalar.dim c B : ℤ) = rank c f + rank c g := by
  let _ := Scalar.scalars c A
  let _ := Scalar.scalars c B
  let _ := Scalar.scalars c C
  let _ : FiniteDimensional ℂ B := hb
  have hg := (Scalar.convert c g).finrank_range_add_finrank_ker
  rw [← Scalar.exact c h] at hg
  unfold rank Scalar.dim
  dsimp only
  omega

theorem at_start {f : A ⟶ B} (hf : Mono f) : rank c f = Scalar.dim c A := by
  let _ := Scalar.scalars c A
  let _ := Scalar.scalars c B
  have hi : Function.Injective (Scalar.convert c f) := (ModuleCat.mono_iff_injective f).mp hf
  exact congrArg (Nat.cast : ℕ → ℤ) (LinearMap.finrank_range_of_inj hi)

theorem at_end {f : A ⟶ B} (h : Scalar.dim c A = 0) (hf : Scalar.finite c A) : rank c f = 0 := by
  let _ := Scalar.scalars c A
  let _ := Scalar.scalars c B
  let _ : FiniteDimensional ℂ A := hf
  have e := (Scalar.convert c f).finrank_range_add_finrank_ker
  have h0 : Module.finrank ℂ A = 0 := h
  unfold rank
  dsimp only
  omega

end Sequence

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.Sequence.at_middle
#print axioms KT3.CI.DP.Hilbert.Sequence.at_start
#print axioms KT3.CI.DP.Hilbert.Sequence.at_end
