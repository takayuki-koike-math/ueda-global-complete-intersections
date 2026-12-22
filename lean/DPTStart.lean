import DPTPrefix
import DPTDelta
import DPTFlagChain

/-! # §2.1. The degree and the auxiliary chain for the original section ring -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical Topology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert.Third
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry KodairaEmbedding ComplexTangent
open KT3.CI.DP.Down.Bertini KT3.CI.DP.Hilbert.Graded


variable {T : Stage} [T2Space T.X] [CompactSpace T.X]

private theorem original_dim (k : ℕ) :
    dimQ (system T) ⊥ k = Module.finrank ℂ (Global (Line.power T.L k)) := by
  change Module.finrank ℂ (LinearMap.range (encode T k)) -
    Module.finrank ℂ (⊥ : Layer T.X) = _
  rw [LinearMap.finrank_range_of_inj (encode_injective T k),finrank_bot,Nat.sub_zero]

/-- A forward difference in the section ring is the backward Hilbert
difference evaluated one index later at each step. -/
private theorem original_shift (n k : ℕ) :
    back n (hilb T) ((k : ℤ) + n) =
      (delta 1 n (fun j => (dimQ (system T) ⊥ j : ℤ)) k : ℂ) := by
  induction n generalizing k with
  | zero =>
    rw [back,delta,hilb,original_dim,Int.cast_natCast,Nat.cast_zero,add_zero,Int.toNat_natCast]
  | succ n ih =>
    rw [back,delta,Int.cast_sub,← ih (k+1),← ih k]
    congr 2 <;> omega

variable [SecondCountableTopology T.X] [ConnectedSpace T.X]
    {r : ℕ} (b : T.A.Pure (r+2)) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = (r+1) • Line.cl T.L)

include hm hp he

theorem start_degree (hd : Degree.top (S := T) b = 1) :
    ∀ᶠ k in atTop, delta 1 (r+2) (fun j => (dimQ (system T) ⊥ j : ℤ)) k = 1 := by
  obtain ⟨z,hz⟩ := eventually_atTop.mp (high_difference b hm hp he hd)
  filter_upwards [eventually_ge_atTop z.toNat] with k hk
  have h := hz ((k : ℤ) + ((r+2 : ℕ) : ℤ)) (by omega)
  rw [original_shift] at h
  exact_mod_cast h

theorem start_chain : ∀ᶠ m in atTop, Chain (system T) m (r+3) ⊥ := by
  obtain ⟨g,hg⟩ := positive_of_veryAmple_power T.L hm hp
  exact high_chain b g hg he

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.start_degree
#print axioms KT3.CI.DP.Hilbert.Third.start_chain
