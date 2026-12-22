import DPKPCancellation
import DPKPCoprime

/-! # KP 2.2(ii). Cancellation in the pencil spanned by the first two generators -/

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

open Filter Set ComplexTangent Down.Bertini
open scoped Topology

open Cartier Cartier.Twist Principal Fractions Along
open scoped nonZeroDivisors
attribute [local instance] CurveIndex.carrierCompact

variable {T : Stage} [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X]
    [ConnectedSpace T.X]

omit [CompactSpace T.X] in
theorem pencil_cancel {r : ℕ} (s : Fin (r+2) → sec T.L.sheaf ⊤) (hs : s 0 ≠ 0)
    (c : Framing T.L.sheaf)
    (h : ∀ x, IsRelPrime ((Section.equations (R := T.A.object) c (s 0)).germ x)
      ((Section.equations (R := T.A.object) c (s 1)).germ x)) :
    ∀ᶠ k in atTop, ∀ u : Global (Line.power T.L k),
      times (s 1) k u ∈ part s 1 (k+1) → u ∈ part s 1 k := by
  have h₁ (k : ℕ) : part s 1 (k+1) = LinearMap.range (times (s 0) k) := by
    have hh := part_step s 0 k
    rw [Fin.val_zero,part_zero,bot_sup_eq] at hh
    exact hh
  filter_upwards [eventually_ge_atTop 1] with k hk
  cases k with
  | zero => omega
  | succ k =>
    intro u hu
    rw [h₁] at hu ⊢
    obtain ⟨v,hv⟩ := hu
    exact coprime_cancel (s 0) (s 1) hs c h k u v hv.symm

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.pencil_cancel
