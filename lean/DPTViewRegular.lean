import DPTView

/-! # §2.2. Lifting a defining equation from a flag member -/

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


variable {X : Type} {B : Series X} {T S : Stage} {i : T.X → X} {m n : ℕ}

/-- The lifted equation has the prescribed zeros along the flag member.
Its restriction is nonzero, so multiplication is injective modulo the
ideal of that member. -/
theorem View.lift_cut [T2Space T.X] [CompactSpace T.X]
    [SecondCountableTopology T.X] [ConnectedSpace T.X] (v : View B T i)
    (C : Cut S (⟨T.X,T.A,Line.power T.L m⟩ : Stage) n) :
    ∃ p ∈ B.R m, (∀ y, p (i y) = 0 ↔ y ∈ Set.range C.i.val.base) ∧
      Regular B (van B i) m p := by
  obtain ⟨_,⟨s,rfl⟩,hz⟩ := encode_zeros (T := T) C
  obtain ⟨x,hx⟩ := exists_off_cut (T := T) C
  have hs : s ≠ 0 := by
    intro h
    exact hx ((hz x).mp (by rw [h,map_zero,Pi.zero_apply]))
  obtain ⟨f,hf,he⟩ := v m
  obtain ⟨p,rfl⟩ := hf s
  refine ⟨p.val,p.property,fun y => (he p y).symm.trans (hz y),?_⟩
  intro k u hu h
  obtain ⟨g,_,hg⟩ := v k
  let w : B.R k := ⟨u,hu⟩
  have hw : g w = 0 := by
    apply encoded_domain (f p) (g w) hs
    intro y
    rw [mul_eq_zero,he,hg]
    exact mul_eq_zero.mp ((mem_van.mp h).2 y)
  exact mem_van.mpr ⟨hu,fun y => (hg w y).mp (by rw [hw,map_zero,Pi.zero_apply])⟩

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.View.lift_cut
