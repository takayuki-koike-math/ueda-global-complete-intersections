import DPDown

/-! # Choosing all point blow-ups and transporting a full tuple to the last stage -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical ContDiff ComplexOrder
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation.Hodge
open ComplexGeometry.AnalyticGeometry.Exhaustion
open ANNS.ChapterIII.Ohsawa
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 65536

open AnalyticGeometry KodairaEmbedding
attribute [local instance] OrderedCech.has_ext

namespace KT3.CI.DP
noncomputable section


open CurveIndex Cartier Cartier.Twist Principal

open PointBlowup

namespace Down

variable {r : ℕ} (V : Fin (r+2) → Stage)
    (cuts : ∀ j : Fin (r+1), Cut (V j.castSucc) (V j.succ) (j.val+1))

variable [∀ j, T2Space (V j).X] (q : (V 0).X) (c : Charts V cuts q)

theorem stages :
    ∃ (U : ℕ → Stage) (π : ∀ k, ∀ hk : k < r+1,
        (U k).A.object ⟶ (V (Fin.succ ⟨k,hk⟩)).A.object),
      ∀ k, ∀ hk : k < r+1, Realizes (V (Fin.succ ⟨k,hk⟩)) (c k hk) (U k) (π k hk) := by
  let U : ℕ → Stage := fun k =>
    if h : k < r+1 then pointStage (V (Fin.succ ⟨k,h⟩)) (c k h) else V 0
  have h (k : ℕ) (hk : k < r+1) :
      ∃ π : (U k).A.object ⟶ (V (Fin.succ ⟨k,hk⟩)).A.object,
        Realizes (V (Fin.succ ⟨k,hk⟩)) (c k hk) (U k) π := by
    unfold U
    rw [dite_eq_left hk]
    exact ⟨_,Realizes.actual⟩
  choose π hπ using h
  exact ⟨U,π,hπ⟩

end Down

theorem Realizes.tuple {Y : TopCat.{0}} [CompactSpace Y] {A : Atlas Y} (b : A.Pure 1)
    {T : Stage} [T2Space T.X] {r : ℕ} {i : A.object ⟶ T.A.object}
    (hi : ClosedEmbedding.Presentation i) {q : Y} {c : Center T.A (i.val.base q) (r+1)}
    {Z : Stage} {π : Z.A.object ⟶ T.A.object} (w : Realizes T c Z π)
    (bx : T.A.Pure (1+(r+1))) {s : Fin (r+1) → sec T.L.sheaf ⊤}
    (tr : IsTransverse i bx s) (hz : NoOtherZeros i s)
    (j : A.object ⟶ Z.A.object) (he : j ≫ π = i) (bz : Z.A.Pure (1+(r+1))) :
    ∃ t : Fin (r+1) → sec Z.L.sheaf ⊤, IsTransverse j bz t ∧ NoOtherZeros j t := by
  cases w
  have hr := Strict.range_of_lift c hi b j he
  obtain ⟨t,⟨_,ht,h0⟩,_⟩ := Strict.global_sections c bx tr hz hi j hr bz
  exact ⟨t,ht,h0⟩

end
end KT3.CI.DP
#print axioms KT3.CI.DP.Down.stages
#print axioms KT3.CI.DP.Realizes.tuple
