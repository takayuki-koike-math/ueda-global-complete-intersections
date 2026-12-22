import DPConnectMember
import DPConnectStep

/-! # §2.2. The full-rank condition implies connectedness at every stage -/
open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle AnalyticGeometry.Cartier.Pullback
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down
noncomputable section

open AnalyticGeometry
variable {T : Stage} {r : ℕ}


variable [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X] [ConnectedSpace T.X]
    {s : Fin (r+1) → sec T.L.sheaf ⊤} {b : T.A.Pure (r+2)} (h : FullRank s b)
    (g : T.L.data.Metric) (hg : g.IsPositive)

include h hg

/-- With a positive polarization, no connectedness input for the individual
intersections is needed. Induction starts with the original manifold. -/
theorem FullRank.connected (k : Fin (r+1)) : ConnectedSpace (partialZero s k.val) := by
  suffices ∀ j : Fin (r+2), ConnectedSpace (partialZero s j.val) from this k.castSucc
  intro j
  induction j using Fin.reverseInduction with
  | last =>
    change ConnectedSpace (partialZero s (r+1))
    rw [partial_top]
    exact isConnected_iff_connectedSpace.mp isConnected_univ
  | cast j ih =>
    obtain ⟨B,hl⟩ := h.liftable j.succ ih
    obtain ⟨m,hm⟩ := B.positive g hg
    exact h.next_connected j B hl m hm

theorem FullRank.common_zero : ∃ q : T.X, ∀ j, q ∈ Strict.zeroSet s j := by
  obtain ⟨x,hx⟩ := (h.connected g hg 0).toNonempty.some
  exact ⟨x,fun j => hx j (Nat.zero_le _)⟩

end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.FullRank.connected
#print axioms KT3.CI.DP.Down.FullRank.common_zero
