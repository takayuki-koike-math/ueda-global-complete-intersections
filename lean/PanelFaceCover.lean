import PanelReading

/-! # Both Stokes covers for the selected metric sphere -/

namespace KT3.SerreRestriction
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ManifoldExteriorDerivative
open StructureDual CanonicalDual IdealSequence SerreTube KahlerOne
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes


open KT3.Normal MovingChart

namespace NormalCover
variable {hi gx} (F : NormalCover hi gx by')

open Set ANNS.FiberRotation
variable (gy : Fundamental.Metric by')


open MeasureTheory
namespace Panels
variable {F gy} (P : Panels F gy)
open KT3.SerreTube.Face ANNS.ChapterIII
variable {s : ℝ}


variable (hs : 0 < s) (hr : s < P.radius)
    [MeasurableSpace Y] [BorelSpace Y]

abbrev outerTube := outerDomain hi gx by' P.patchU P.patchU_mem hs (hr.trans_le P.bound_le)

def outerCover :
    let D := P.outerTube hs hr
    Face.Cover D.C D.D (LocalDisk.periodMeasure (HodgeVolume.dV gy)) P.faceIndex
      (fun p => D.C.chart (P.faceIndex p) (P.param s p))
      (fun p => Face.orient .outside (P.unsigned s p)) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let T := metricTube hi gx by'
  let D := P.outerTube hs hr
  have hbound := hr.trans_le P.bound_le
  let B := T.outerChart bx.positiveAtlas (Atlas.Pure.paired_dim _) hs hbound
  let Q := fun x => T.localChart P.patchU P.patchU_mem hbound x (B x)
  have hp := fun x => T.continuous_projection_face hbound .outside (Q x)
  have h := PiecePanel.cover (B := D.D)
    (fun x l => P.pieceReading hs hr .outside x (B x) l) hp
    P.C.measurable_piece (P.faceSource hs.le hr) (Classical.arbitrary Y)
  rw [angular_seam] at h
  exact h

abbrev innerTube := innerDomain hi gx by' P.patchU P.patchU_mem hs (hr.trans_le P.bound_le)

def innerCover :
    let D := P.innerTube hs hr
    letI : CompactSpace D.M := (inferInstance : CompactSpace X)
    Face.Cover D.C D.D (LocalDisk.periodMeasure (HodgeVolume.dV gy)) P.faceIndex
      (fun p => D.C.chart (P.faceIndex p) (P.param s p))
      (fun p => Face.orient .inside (P.unsigned s p)) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let T := metricTube hi gx by'
  let D := P.innerTube hs hr
  letI : CompactSpace D.M := (inferInstance : CompactSpace X)
  have hbound := hr.trans_le P.bound_le
  let B := T.innerChart bx.positiveAtlas (Atlas.Pure.paired_dim _) hs hbound
  let Q := fun x => T.localChart P.patchU P.patchU_mem hbound x (B x)
  have hp := fun x => T.continuous_projection_face hbound .inside (Q x)
  have h := PiecePanel.cover (B := D.D)
    (fun x l => P.pieceReading hs hr .inside x (B x) l) hp
    P.C.measurable_piece (P.faceSource hs.le hr) (Classical.arbitrary Y)
  rw [angular_seam] at h
  exact h

end Panels
end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.NormalCover.Panels.outerCover
#print axioms KT3.SerreRestriction.NormalCover.Panels.innerCover
