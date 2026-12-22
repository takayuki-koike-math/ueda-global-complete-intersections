import DPOriginalSections
import DPStrictMembers

/-! # The original general members and their strict transforms -/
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

variable {T : Stage} [T2Space T.X] [CompactSpace T.X]
    [SecondCountableTopology T.X] [ConnectedSpace T.X] {r : ℕ}
    {s : Fin (r+1) → sec T.L.sheaf ⊤} {b : T.A.Pure (r+2)}

/-- The chosen members determine the curve, its lift and the unique divided
tuple. The zero set of each divided section is the corresponding strict
transform, and the intersection is transverse with no extra zeros. -/
theorem FullRank.strict_transforms (h : FullRank s b)
    (hc : ∀ j : Fin (r+1), ConnectedSpace (partialZero s j.val))
    (q : T.X) (hq : ∀ j, q ∈ Strict.zeroSet s j) (d : Center T.A q (r+1)) :
    let R := (h.selected hc).row b 0
    ∃ (bu : d.atlas.Pure (1+(r+1))) (j : R.V.A.object ⟶ d.atlas.object),
      ClosedEmbedding.Presentation j ∧ j ≫ d.morphism = R.incl ∧
      Set.range (show R.V.X → d.space from j.val.base) = Strict.transform d (partialZero s 0) ∧
      ∃! t : Fin (r+1) → sec (Blow.corrected d T.L).sheaf ⊤,
        Blow.Factorizes d T.L s t ∧ IsTransverse j bu t ∧ NoOtherZeros j t ∧
        (∀ a, Strict.zeroSet t a = Strict.transform d (Strict.zeroSet s a)) ∧
        (⋂ a, Strict.zeroSet t a) = Strict.transform d (partialZero s 0) := by
  let P := h.selected hc
  obtain ⟨p,rfl⟩ : q ∈ Set.range (show (P.row b 0).V.X → T.X from (P.row b 0).incl.val.base) := by
    rw [(P.row b 0).image_eq]
    exact fun j _ => hq j
  have bt : T.A.Pure (1+(r+1)) := by rw [Nat.add_comm 1 (r+1)]; exact b
  have bu : d.atlas.Pure (1+(r+1)) := by rw [Nat.add_comm 1 (r+1)]; exact d.pure b
  have tr := h.original hc bt
  obtain ⟨j,hj,e,hr,t,⟨ht,ht',hz⟩,hu⟩ := P.strict_sections b bt tr _ hq d bu
  refine ⟨bu,j,hj,e,hr,t,⟨ht,ht',hz,?_,?_⟩,fun u h' => hu u ⟨h'.1,h'.2.1,h'.2.2.1⟩⟩
  · exact Strict.member (q := p) d ht bt tr
  exact (Strict.zero_image bu (Blow.corrected d T.L).rank ht' hz).trans hr

end Down

end
end KT3.CI.DP
#print axioms KT3.CI.DP.Down.FullRank.strict_transforms
