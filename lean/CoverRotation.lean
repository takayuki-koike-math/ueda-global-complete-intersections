import VerticalOrientation
import CoverSpin
import LinearAngularFrame

/-! # The normal transition of two linear, positively oriented panels is a rotation -/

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
variable (by' : A.Pure (q+1))
open ANNS.BoxFormStokes

namespace NormalCover
variable {hi gx by'} (F : NormalCover hi gx by')


def LinearFrames : Prop :=
  letI := by'.charted
  letI := bx.charted
  letI := bx.real ∞
  ∀ k, (F.V k).IsLinear

theorem rotations (h : F.LinearFrames) : F.Rotations := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  intro a b y hy z
  obtain ⟨D,he,hn⟩ := (h a).transition (h b) y
  let p := F.point a
  let r := F.point b
  have h₁ : y ∈ (by'.coord p).source := (F.oriented a).sub hy.1
  have h₂ : y ∈ (by'.coord r).source := (F.oriented b).sub hy.2
  have ht : by'.coord r y ∈ ((by'.coord r).symm.trans (by'.coord p)).source := by
    refine ⟨(by'.coord r).map_source h₂,?_⟩
    change (by'.coord r).symm (by'.coord r y) ∈ (by'.coord p).source
    rwa [(by'.coord r).left_inv h₂]
  have hd := (Atlas.Pure.transition (by'.admitted r) (by'.admitted p)).forward _ ht
  have hp : 0 < D.det := (F.oriented a).vertical_positive (F.oriented b) F.pos hy D he
    ⟨hd.differentiableAt.restrictScalars ℝ,by'.orientation r p ht⟩
  have hD : D 1 = F.change a b y := congrArg Prod.snd
    ((F.V a).e.injective ((he 1).symm.trans (F.change_one a b y)))
  have hr : D z = z * D 1 := Plane.rotation D.toLinearMap hn hp z
  rw [he,hr,hD]

end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.NormalCover.rotations
