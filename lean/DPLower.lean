import DPDown
import DPLowerStep

/-! # §2.2. Successive transverse restrictions of the same global sections

Stage k has dimension k+1. Its tuple consists of the k equations still
to be imposed. On restricting to the next smaller stage the first
equation drops out. All remaining sections restrict under one common
line isomorphism, without introducing any rank assumption on the tuple. -/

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


variable {r : ℕ} (V : Fin (r+2) → Stage)
    (cuts : ∀ j : Fin (r+1), Cut (V j.castSucc) (V j.succ) (j.val+1))

structure Sections where
  tuple : ∀ k : ℕ, ∀ hk : k < r+2, Fin k → sec (V ⟨k,hk⟩).L.sheaf ⊤
  along : ∀ k : ℕ, ∀ h : k < r+1, Restricts (cuts ⟨k,h⟩)
    (tuple (k+1) (Nat.succ_lt_succ h)) (tuple k (Nat.lt_succ_of_lt h))

theorem empty_tuple {S : Stage} (b : S.A.Pure (1+0))
    (t : Fin 0 → sec S.L.sheaf ⊤) :
    IsTransverse (𝟙 S.A.object) b t ∧ NoOtherZeros (𝟙 S.A.object) t := by
  constructor
  · intro y
    obtain ⟨U,hU,⟨a⟩⟩ := slice_frame S.L.rank y
    exact ⟨U,a,hU,funext fun j => Fin.elim0 j,
      fun _ => ⟨0,funext fun j => Fin.elim0 j⟩⟩
  exact fun x _ _ _ _ => ⟨x,rfl⟩

namespace Sections
variable {V cuts} (P : Sections V cuts)

abbrev top : Fin (r+1) → sec (V (Fin.last (r+1))).L.sheaf ⊤ :=
  P.tuple (r+1) (Nat.lt_succ_self _)

theorem level (k : ℕ) (hk : k < r+2) (b : (V ⟨k,hk⟩).A.Pure (1+k)) :
    IsTransverse (incl V cuts k hk) b (P.tuple k hk) ∧
      NoOtherZeros (incl V cuts k hk) (P.tuple k hk) := by
  induction k with
  | zero =>
    rw [incl]
    exact empty_tuple (S := V 0) b _
  | succ k ih =>
    have h := Nat.lt_of_succ_lt_succ hk
    have bh : (V ⟨k,Nat.lt_succ_of_lt h⟩).A.Pure (1+k) := by
      rw [Nat.add_comm 1 k]
      exact (cuts ⟨k,h⟩).small
    obtain ⟨tr,hz⟩ := ih (Nat.lt_succ_of_lt h) bh
    rw [incl]
    exact (P.along k h).step (Nat.add_comm k 1) tr hz b

theorem result (bx : (V (Fin.last (r+1))).A.Pure (1+(r+1))) :
    IsTransverse (curve V cuts) bx P.top ∧ NoOtherZeros (curve V cuts) P.top :=
  P.level (r+1) (Nat.lt_succ_self _) bx

end Sections

end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.empty_tuple
#print axioms KT3.CI.DP.Down.Sections.level
#print axioms KT3.CI.DP.Down.Sections.result
