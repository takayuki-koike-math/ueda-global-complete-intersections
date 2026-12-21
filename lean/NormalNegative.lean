import NormalNegativeEdge
import NormalCharacter

/-! # Nontriviality of the inverse powers of the normal line -/
open CategoryTheory TopologicalSpace
open scoped Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterIII.ComplexGeometry HolBundle FiberExpansion
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7200
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

open KT3.IdealSequence KT3.LaurentFamily ANNS.ChapterIII.ComplexTangent

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
export KT3.FlatPicard (negative negative_closed negative_transition negative_class)

variable {X Y : TopCat.{0}} [CompactSpace X] [T2Space X]
    {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object}
    {J : Type} {U : J → Opens Y} {q : ℕ} {bx : AX.Pure (q+1+1)}
    (P : ProductCover i U (q+1)) (by' : A.Pure (q+1))
    (hi : ClosedEmbedding.Presentation i)
    (cov : iSup U = ⊤) (N : Edges U Torus) (cl : Cech.Closed N) (hn : P.Normalized N)

include cov cl hn in
theorem negative_picard (m : ℕ) :
    sheafI A.object (Cech.classOf cov (negative N m) (negative_closed cl m)) =
      Line.cl (Line.dual (Line.power (normalLine hi bx by') m)) :=
  FlatPicard.negative_character cov cl _ (normal_character by' hi P cov N cl hn) m

include cov cl hn in
theorem negative_unitary (m : ℕ) :
    HasFlatStructure (Line.dual (Line.power (normalLine hi bx by') m)) :=
  FlatPicard.negative_flat cov cl _ (normal_character by' hi P cov N cl hn) m

include cov cl hn in
theorem negative_nonzero (noExt : Nonextension hi bx by') {m : ℕ} (hm : 0 < m) :
    Cech.classOf cov (negative N m) (negative_closed cl m) ≠ 0 := by
  have he := (normal_nonextension_iff by' hi P cov N cl hn).mp noExt
  exact fun h => FlatPicard.negative_exclusion cov cl (pullUnit i) he hm 0
    ((map_zero _).trans h.symm)

include cov cl hn in
theorem negative_nontrivial (noExt : Nonextension hi bx by') {m : ℕ} (hm : 0 < m) :
    ¬ Isomorphic (Line.dual (Line.power (normalLine hi bx by') m)) (Line.trivial A) := by
  intro e
  have hemb : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := hemb.toIsEmbedding.t2Space
  let : CompactSpace Y := hemb.compactSpace
  let := by'.charted
  let := ChartedSpace.secondCountable_of_sigmaCompact (H (q+1)) Y
  apply P.negative_nonzero by' hi cov N cl hn noExt hm
  apply FlatPicard.injective A
  exact (P.negative_picard (bx := bx) by' hi cov N cl hn m).trans
    (((Line.eq_iff _ _).mpr e).trans ((Line.zero A).trans (map_zero _).symm))

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.negative_picard
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.negative_unitary
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.negative_nonzero
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.negative_nontrivial
