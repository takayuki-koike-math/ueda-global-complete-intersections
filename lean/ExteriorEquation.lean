import IdealFrameGradient

/-! # The equation in any local ideal frame is invertible off the image -/
open CategoryTheory TopologicalSpace Filter
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry AnalyticGeometry
open Descent Descent.Frame
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 6000

namespace KT3.IdealSequence
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {U : Opens X} {x : X}

theorem eqn_ne (hi : ClosedEmbedding.Presentation i)
    (a : Frame (sheaf i) U) (hx : x ∈ U) (ho : x ∉ Set.range i.val.base) :
    Atlas.extend (eqn a) x ≠ 0 := by
  let D : Opens X := ⟨(Set.range i.val.base)ᶜ,hi.closed.isClosed_range.isOpen_compl⟩
  let T := U ⊓ D
  have h : T ≤ U := inf_le_left
  have ht : x ∈ T := ⟨hx,ho⟩
  have h1 : (1 : Sections AX.object.space T) ∈ (defining i).onOpen T :=
    (vanishing_iff _).mpr fun z hz => (z.property.2 hz).elim
  let s : sec (sheaf i) T := ⟨(1 : Sections AX.object.space T),h1⟩
  let c : AX.Ring T := val a h s
  have e : 1 = c.val ⟨x,ht⟩ * (eqn a).val ⟨x,hx⟩ :=
    congrArg (fun u : AX.Ring T => u.val ⟨x,ht⟩) (eqn_multiple a h s)
  intro hz
  have hz' : (eqn a).val ⟨x,hx⟩ = 0 :=
    (Atlas.extend_eq (eqn a) ⟨_,hx⟩).symm.trans hz
  rw [hz',mul_zero] at e
  exact one_ne_zero e

theorem eqn_zero_iff (hi : ClosedEmbedding.Presentation i)
    (a : Frame (sheaf i) U) (hx : x ∈ U) :
    Atlas.extend (eqn a) x = 0 ↔ x ∈ Set.range i.val.base := by
  constructor
  · exact fun h => Classical.byContradiction fun ho => eqn_ne hi a hx ho h
  · rintro ⟨y,rfl⟩
    exact zero y hx a

end
end KT3.IdealSequence

#print axioms KT3.IdealSequence.eqn_ne
#print axioms KT3.IdealSequence.eqn_zero_iff
