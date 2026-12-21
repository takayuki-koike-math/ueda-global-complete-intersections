import Proposition41Framed
import FlatPower
import NormalPicard
import IntrinsicNormal

/-! # Intrinsic normal bundle and its unitary character in Proposition 4.1 -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000

open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual HolBundle
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
open AnalyticGeometry.Picard.Torus (realEquiv)

namespace KT3.LaurentFamily
noncomputable section

open KahlerOne
variable {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  [ConnectedSpace Y]
  {J Q : Type} {U : J → Opens Y} {A : Atlas Y} {AX : Atlas X}
  {q : ℕ} {bx : AX.Pure (q+1+1)} (by' : A.Pure (q+1)) {i : A.object ⟶ AX.object}

variable (hi : ClosedEmbedding.Presentation i)
  (gx : Fundamental.Metric bx) (hx : gx.Kahler)

open SerreRestriction NormalCover Laurent Leading
open Transverse
open AnalyticGeometry.Potentials.FlatLines HolBundle ANNS.ChapterIII.ComplexTangent
open StepTwo
set_option synthInstance.maxSize 65536


def normalLine (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (q+1+1))
    (by' : A.Pure (q+1)) : HolBundle.Object A 1 := by
  let := bx.charted
  let := ChartedSpace.secondCountable_of_sigmaCompact (H (q+1+1)) X
  exact IntrinsicNormal.normal hi bx by'

abbrev Nonextension (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (q+1+1))
    (by' : A.Pure (q+1)) :=
  FlatPicard.NoExtension (ResidueStalks.immersion hi).regular (normalLine hi bx by')

variable (P : ProductCover i U (q+1))
    (cov : iSup U = ⊤) (N : Edges U Torus) (cl : Cech.Closed N) (hn : P.Normalized N)

omit [PreconnectedSpace X] [ConnectedSpace Y] in
include hn in
theorem normal_character :
    sheafI A.object (Cech.classOf cov N cl) = Line.cl (normalLine hi bx by') := by
  let := bx.charted
  let := ChartedSpace.secondCountable_of_sigmaCompact (H (q+1+1)) X
  exact (P.normal_picard hi bx by' cov N cl hn).trans
    (IntrinsicNormal.normal_class hi bx by').symm

omit [PreconnectedSpace X] [ConnectedSpace Y] in
theorem normal_flat (hp : P.Parallel) (cov : iSup U = ⊤) :
    HasFlatStructure (normalLine hi bx by') := by
  obtain ⟨a,ha,hn⟩ := P.exists_normalized cov hp
  exact (sheaf_image_iff (R := A.object) (normalLine hi bx by').rank).mp
    ⟨Cech.classOf cov a ha,normal_character by' hi P cov a ha hn⟩

omit [PreconnectedSpace X] [ConnectedSpace Y] in
include hn in
theorem normal_nonextension_iff :
    Nonextension hi bx by' ↔
      ∀ m : ℕ, 0 < m → ∀ u, pullUnit i u ≠ m • Cech.classOf cov N cl := by
  have hemb : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := hemb.toIsEmbedding.t2Space
  let : CompactSpace Y := hemb.compactSpace
  let := by'.charted
  let := ChartedSpace.secondCountable_of_sigmaCompact (H (q+1)) Y
  exact FlatPicard.exclusion_iff (ResidueStalks.immersion hi).regular (normalLine hi bx by')
    _ (normal_character by' hi P cov N cl hn)

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.normal_character
#print axioms KT3.LaurentFamily.normal_flat
#print axioms KT3.LaurentFamily.normal_nonextension_iff
