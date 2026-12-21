import LinearProductType
import LinearMatched

/-! # The geometric infinite type hypothesis on the selected products in §4 -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {n : ℕ} {J : Type} {U : J → Opens Y}
    {j k : J} {p : Y}

open Descent Descent.Frame KT3.IdealSequence KT3.SerreRestriction.StepTwo
variable {M : Modules.Mod AX.object.space.toRingedSpace}
    {s : Fin 1 → Frame.sec M ⊤} {N : Edges U Torus} {bx : AX.Pure (n+1)}

variable [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] {T : Opens X}

/-- The fixed ideal frames of §4 can be used even when the original
systems of successive types used unrelated covers and local frames. -/
theorem product_infinite_type (D : KT3.LocalChoice.Selection i n T)
    {N : Edges D.U Torus} (hn : D.product.Normalized N)
    (hi : ClosedEmbedding.Presentation i) (by' : A.Pure n)
    (hM : Modules.Invertible M) (h : IsTransverse i bx s) (hz : NoOtherZeros i s)
    (hinf : InfiniteType i s) : D.product.InfiniteIdealType N := by
  choose e he using fun j => matched_frame hM h hz (D.product.frame j)
  exact matched_infinite_type D.product hn D.g D.distinct D.contains D.cover hi by' hM h hinf e he

end
end KT3.CI
#print axioms KT3.CI.product_infinite_type
