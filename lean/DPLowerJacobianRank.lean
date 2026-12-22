import DPLowerJacobianDisk

/-! # §2.2. Full ambient Jacobian rank gives the successive transverse cuts -/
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

def Member.Lifts {S : Set T.X} {d : ℕ} (B : Member T S d) : Prop :=
  ∀ (x : B.V.X) (f : H 1 → T.X), f 0 = B.incl.val.base x →
    (Atlas.plain 1).RegularAt T.A f 0 → (∀ᶠ t in 𝓝 0, f t ∈ S) →
      ∃ g : H 1 → B.V.X, g 0 = x ∧ (Atlas.plain 1).RegularAt B.V.A g 0 ∧
        ∀ᶠ t in 𝓝 0, B.incl.val.base (g t) = f t

variable {s : Fin (r+1) → sec T.L.sheaf ⊤} {b : T.A.Pure (r+2)}
    [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X] [ConnectedSpace T.X]

theorem Selected.lifts (P : Selected s) (b : T.A.Pure (r+2)) (j : Fin (r+2)) :
    (P.row b j).Lifts := by
  unfold Selected.row
  split
  · rename_i hj
    intro x f ef hf hm
    let S := partialZero s j.val
    let a := P.smooth ⟨j.val,hj⟩
    let g (t : H 1) : S := if ht : f t ∈ S then ⟨f t,ht⟩ else x
    have eg : (Subtype.val ∘ g) =ᶠ[𝓝 0] f := by
      filter_upwards [hm] with t ht
      change f t ∈ S at ht
      simp only [Function.comp_apply,g,dite_eq_left ht]
    have hg : (Atlas.plain 1).RegularAt a.atlas g 0 :=
      (a.regularAt_iff g 0).mpr (hf.congr eg.symm)
    exact ⟨g,Subtype.ext (eg.eq_of_nhds.trans ef),hg,eg⟩
  · intro x f ef hf _
    exact ⟨f,ef,hf,Eventually.of_forall fun _ => rfl⟩

variable (h : FullRank s b) (hc : ∀ j : Fin (r+1), ConnectedSpace (partialZero s j.val))

include h hc in
theorem FullRank.transverse : (h.selected hc).Transverse b := by
  intro j x hx
  let P := h.selected hc
  let B := P.row b j.succ
  have hx' : B.incl.val.base x ∈ partialZero s j.val :=
    (partial_next s j _).mpr ⟨B.contains x,hx⟩
  obtain ⟨W,a,f,hw,ef,hf,hj⟩ := h.disk hc j _ hx'
  obtain ⟨g,eg,hg,eh⟩ := P.lifts b j.succ x f ef hf (hj.mono fun _ ht => ht.1)
  let w : B.V.X → H 1 := fun y _ => components s a (B.incl.val.base y) j
  have hgood : B.V.A.Good w x := by
    apply Atlas.good_pi.mpr
    intro k
    exact (Atlas.good_pi.mp (components_good s a hw) j).comp
      (Atlas.regular_of_morphism B.incl x)
  refine ⟨W,a,hw,disk_rank (Z := B.V.X) (B := B.V.A) (z := x) B.b w hgood g hg eg ?_⟩
  filter_upwards [hj,eh] with t ht he
  funext k
  change components s a (B.incl.val.base (g t)) j = t k
  rw [show B.incl.val.base (g t) = _ from he,ht.2]
  exact congrArg t (Subsingleton.elim _ _)

end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Selected.lifts
#print axioms KT3.CI.DP.Down.FullRank.transverse
