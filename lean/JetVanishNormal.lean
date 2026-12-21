import JetVanishLine
import NormalNegative

/-! # Non-torsion of the normal line and the coefficient equations -/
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

variable {X Y : TopCat.{0}} [CompactSpace X] [T2Space X]
    {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object}
    {J : Type} {U : J → Opens Y} {q : ℕ} {bx : AX.Pure (q+1+1)}
    (P : ProductCover i U (q+1)) (by' : A.Pure (q+1))
    (hi : ClosedEmbedding.Presentation i)
    (cov : iSup U = ⊤) (N : Edges U Torus) (cl : Cech.Closed N) (hn : P.Normalized N)

include hn in
theorem normal_nontorsion_iff :
    FlatPicard.Nontorsion (normalLine hi bx by') ↔
      ∀ m, 0 < m → Cech.classOf cov (negative N m) (negative_closed cl m) ≠ 0 := by
  have hemb : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := hemb.toIsEmbedding.t2Space
  let : CompactSpace Y := hemb.compactSpace
  let := by'.charted
  let := ChartedSpace.secondCountable_of_sigmaCompact (H (q+1)) Y
  exact FlatPicard.nontorsion_iff _ cov N cl (normal_character by' hi P cov N cl hn)

include cov cl hn in
theorem normal_nontorsion (noExt : Nonextension hi bx by') :
    FlatPicard.Nontorsion (normalLine hi bx by') :=
  (P.normal_nontorsion_iff by' hi cov N cl hn).mpr fun _ hm =>
    P.negative_nonzero by' hi cov N cl hn noExt hm

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.normal_nontorsion_iff
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.normal_nontorsion
