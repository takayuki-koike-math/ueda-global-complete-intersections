import DPBertiniFlag
import DPConnectFlag

/-! # Selecting smooth connected flags without changing the common zero locus -/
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


variable (b : T.A.Pure (r+2)) (s : Fin (r+1) → sec T.L.sheaf ⊤)

theorem rank_identity (m : ℕ) : RowRank (n := m) (m := m) (fun i j => if j = i then 1 else 0) := by
  intro v
  refine ⟨v,?_⟩
  funext i
  simp [applyMatrix_apply,ite_mul]

theorem same_curve (A : Fin (r+1) → H (r+1)) (ha : RowRank A) :
    partialZero (combine s A) 0 = partialZero s 0 := by
  have hinj : Function.Injective (applyMatrix A) :=
    LinearMap.injective_iff_surjective.mpr (show Function.Surjective (applyMatrix A).toLinearMap from ha)
  ext y
  obtain ⟨U,hu,⟨a⟩⟩ := slice_frame T.L.rank y
  have he (t : Fin (r+1) → sec T.L.sheaf ⊤) :
      y ∈ partialZero t 0 ↔ components t a y = 0 :=
    ⟨fun h => funext fun j => (Strict.zero_iff t a hu j).mp (h j (Nat.zero_le _)),
      fun h j _ => (Strict.zero_iff t a hu j).mpr (congrFun h j)⟩
  rw [he,he,(local_formula s A a hu).eq_of_nhds,Function.comp_apply]
  exact ⟨fun e => hinj (e.trans (map_zero _).symm),fun e => by rw [e,map_zero]⟩

variable [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X]

theorem dense_same_curve (h : TransverseBase b s) :
    Dense {A : Fin (r+1) → H (r+1) |
      RowRank A ∧ FullRank (combine s A) b ∧ partialZero (combine s A) 0 = partialZero s 0} := by
  apply (dense_general b s h (rank_identity _)).mono
  intro A hA
  exact ⟨hA.1,full_rank b s hA,same_curve s A hA.1⟩

theorem reselect [ConnectedSpace T.X] (h : TransverseBase b s)
    (g : T.L.data.Metric) (hg : g.IsPositive) :
    ∃ t : Fin (r+1) → sec T.L.sheaf ⊤, FullRank t b ∧
      (∀ j : Fin (r+1), ConnectedSpace (partialZero t j.val)) ∧
      partialZero t 0 = partialZero s 0 := by
  obtain ⟨A,_,ha,he⟩ := (dense_same_curve b s h).nonempty
  exact ⟨_,ha,ha.connected g hg,he⟩

end Bertini
end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Bertini.rank_identity
#print axioms KT3.CI.DP.Down.Bertini.same_curve
#print axioms KT3.CI.DP.Down.Bertini.dense_same_curve
#print axioms KT3.CI.DP.Down.Bertini.reselect
