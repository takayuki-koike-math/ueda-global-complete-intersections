import VolumeFrame
import IdealFrameGradient
import AdjunctionVolumeChart
import ANNS.ChapterIII.AdjunctionImmersion

/-! # Residue frames normalized by the derivative of a defining equation -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical nonZeroDivisors
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.Coherence
open KT3.IdealSequence KT3.StructureDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
namespace KT3.ResidueStalks
noncomputable section

open ANNS.ChapterIII.ComplexTangent
open AnalyticGeometry.Adjunction ScalarRestriction VolumeFrame
open Descent.Frame Filter
open scoped Topology

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {d : ℕ}
    {i : A.object ⟶ AX.object} {bx : AX.Pure (d+1)} {by' : A.Pure d}


structure Patch (i : A.object ⟶ AX.object) (bx : AX.Pure (d+1)) (by' : A.Pure d) where
  U : Opens X
  a : Descent.Frame (sheaf i) U
  q : X
  p : Y
  w : H (d+1)
  sourceX : U ≤ Tangent.window bx q
  sourceY : pre i.val.toShHom U ≤ Tangent.window by' p
  transverse : ∀ y : Y, i.val.base y ∈ U →
    grad bx q (Atlas.extend (eqn a)) (i.val.base y) w ≠ 0

theorem immersion (hi : ClosedEmbedding.Presentation i) : A.Immersion AX i.val.base :=
  immersion_of_stalks (A := AX) (B := A) i (ClosedEmbedding.surjective hi)

end
end KT3.ResidueStalks
#print axioms KT3.ResidueStalks.immersion
