import DPLowerOriginal
import DPOriginalTuple

/-! # Strict transforms of the original members on the prescribed point blow-up -/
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
    {s : Fin (r+1) → sec T.L.sheaf ⊤} (P : Selected s) (b : T.A.Pure (r+2))

/-- The quotient sections are unique with their prescribed product. Their common
zero locus is the closure of the inverse image of the punctured curve. -/
theorem Selected.strict_sections (bt : T.A.Pure (1+(r+1)))
    (tr : IsTransverse (P.row b 0).incl bt s)
    (q : T.X) (hq : ∀ j, q ∈ Strict.zeroSet s j) (d : Center T.A q (r+1))
    (bu : d.atlas.Pure (1+(r+1))) :
    ∃ j : (P.row b 0).V.A.object ⟶ d.atlas.object,
      ClosedEmbedding.Presentation j ∧ j ≫ d.morphism = (P.row b 0).incl ∧
      Set.range (show (P.row b 0).V.X → d.space from j.val.base) =
        Strict.transform d (partialZero s 0) ∧
      ∃! t : Fin (r+1) → sec (Blow.corrected d T.L).sheaf ⊤,
        Blow.Factorizes d T.L s t ∧ IsTransverse j bu t ∧ NoOtherZeros j t := by
  obtain ⟨p,rfl⟩ : q ∈ Set.range (show (P.row b 0).V.X → T.X from (P.row b 0).incl.val.base) := by
    rw [(P.row b 0).image_eq]
    exact fun j _ => hq j
  let R := P.row b 0
  let : T2Space R.V.X := R.t2
  let : CompactSpace R.V.X := R.compact
  let : SecondCountableTopology R.V.X := R.countable
  have hz := P.no_extra b
  obtain ⟨j,hj,he,_⟩ := Strict.lift_exists (A := R.V.A) (q := p) d R.closed R.b bt T.L tr hz
  have hr := Strict.range_of_lift (A := R.V.A) (q := p) d R.closed R.b j he
  refine ⟨j,hj,he,?_,Strict.global_sections (q := p) d bt tr hz R.closed j hr bu⟩
  exact hr.trans (congrArg (Strict.transform d) R.image_eq)

end Down

end
end KT3.CI.DP
#print axioms KT3.CI.DP.Down.Selected.strict_sections
