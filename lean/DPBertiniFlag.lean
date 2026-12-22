import DPBertiniBase

/-! # Simultaneous Bertini for the successive intersections of the ordered members -/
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
namespace Bertini

variable {T : Stage} {n m r N : ℕ} {x : T.X} {U : Opens T.X}


variable (b : T.A.Pure (r+2)) (s : Fin n → sec T.L.sheaf ⊤)

def general : Set (Fin (r+1) → H n) :=
  {A | RowRank A} ∩ ⋂ j : Fin (r+1), rows n j ⁻¹' goodOn b s (r-j.val+1) univ

theorem full_rank {A : Fin (r+1) → H n} (h : A ∈ general b s) : FullRank (combine s A) b := by
  intro j x hx
  obtain ⟨W,a,hw,hd⟩ := (mem_iInter.mp h.2 j : rows n j A ∈ goodOn b s _ univ) x trivial
  refine ⟨W,a,hw,hd ?_⟩
  exact (suffix_zero (combine s A) j a hw).mp hx

variable [CompactSpace T.X]

theorem open_general : IsOpen (general b s) := by
  refine (isOpen_rowRank _ _).inter (isOpen_iInter_of_finite fun j => ?_)
  exact (open_goodOn b s _ isCompact_univ).preimage (rows n j).continuous

variable [T2Space T.X] [SecondCountableTopology T.X]

theorem dense_general (h : TransverseBase b s) {C : Fin (r+1) → H n} (hc : RowRank C) :
    Dense (general b s) := by
  apply (dense_rowRank_of_nonempty hc).inter_of_isOpen_left _ (isOpen_rowRank _ _)
  apply dense_iInter_of_isOpen
  · intro j
    exact (open_goodOn b s _ isCompact_univ).preimage (rows n j).continuous
  intro j
  exact (dense_goodOn b s h (hc.suffix j)).preimage (open_rows n j)

theorem general_members (s : Fin (r+2) → sec T.L.sheaf ⊤)
    (h : TransverseBase b s) : IsOpen (general b s) ∧ Dense (general b s) := by
  obtain ⟨C,hc⟩ := (dense_rowRank r).nonempty
  exact ⟨open_general b s,dense_general b s h hc⟩

end Bertini
end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Bertini.full_rank
#print axioms KT3.CI.DP.Down.Bertini.open_general
#print axioms KT3.CI.DP.Down.Bertini.dense_general
#print axioms KT3.CI.DP.Down.Bertini.general_members
