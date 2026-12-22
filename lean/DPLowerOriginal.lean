import DPLowerJacobianRank

/-! # §2.2. The common zero curve is cut out by the original tuple -/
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
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down
noncomputable section

open AnalyticGeometry
variable {T : Stage} {r : ℕ}

theorem suffix_all (s : Fin (r+1) → sec T.L.sheaf ⊤) : suffix s 0 = s := by
  funext j
  exact congrArg s (show suffixIndex 0 j = j from Fin.ext (Nat.zero_add _))

variable {s : Fin (r+1) → sec T.L.sheaf ⊤} {b : T.A.Pure (r+2)}
    [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X] [ConnectedSpace T.X]
    (h : FullRank s b) (hc : ∀ j : Fin (r+1), ConnectedSpace (partialZero s j.val))

theorem FullRank.original (bt : T.A.Pure (1+(r+1))) :
    IsTransverse ((h.selected hc).row b 0).incl bt s := by
  intro p
  let A := (h.selected hc).row b 0
  let x : T.X := A.incl.val.base p
  have hx : x ∈ partialZero s 0 := A.contains p
  obtain ⟨W,a,hw,ha⟩ := h 0 x hx
  rw [suffix_all] at ha
  refine ⟨W,a,hw,?_,rank_dimension (x := x) (f := components s a) b bt (by omega) ha⟩
  funext j
  exact (Strict.zero_iff s a hw j).mp (hx j (Nat.zero_le _))

end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.suffix_all
#print axioms KT3.CI.DP.Down.FullRank.original
