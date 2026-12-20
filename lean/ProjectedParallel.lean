import ProjectedFrame
import MixedPrimitive
import ParallelRestrict

/-! # Parallel frames for the actual projected connection on the half-radius tube -/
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


open ANNS.ManifoldSimplexCurrents ANNS.ManifoldFormMaps ANNS.ChapterIII
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

namespace Projected

variable [T2Space Y] (gy : Fundamental.Metric by') (hX : gx.Kahler) (hY : gy.Kahler) (v : Space gy)

variable (w : HolOne bx) (j : NormalCover.chartIndex bx) {x : X}
    (hx : radius hi gx by' x ≤ bound hi gx by' / 2)
    (hj : letI := bx.charted
          x ∈ ((centers bx).chart j).source)

include hX hY hx hj in
theorem local_frame
    (a : ℂ) (ha : ‖a‖ = 1) :
    letI := bx.charted
    let c := (centers bx).chart j
    ∃ U, IsOpen U ∧ c x ∈ U ∧ U ⊆ c.target ∧
      ∃ T : TubeFrame U (coordinate c (connection hi gx gy v))
        (-(coordinate c (mixed bx w))), T.ε (c x) = a := by
  let := by'.charted
  let := bx.charted
  let y := projection hi gx by' x
  exact local_frame_of_primitives hi gx gy v w j hx hj
    (mixed_primitive gy hY (holomorphic gy v) y _ ((by'.coord y).map_source (by'.mem y)))
    (mixed_primitive gx hX w x _ ((bx.coord x).map_source (bx.mem x))) a ha

include hX hY hx hj in
theorem frame_ball (a : ℂ) (ha : ‖a‖ = 1) :
    letI := bx.charted
    let c := (centers bx).chart j
    ∃ r : ℝ, 0 < r ∧ Metric.ball (c x) r ⊆ c.target ∧
      ∃ T : TubeFrame (Metric.ball (c x) r) (coordinate c (connection hi gx gy v))
        (-(coordinate c (mixed bx w))), T.ε (c x) = a := by
  let := bx.charted
  intro c
  obtain ⟨U,ho,hm,hs,T,he⟩ := local_frame hi gx gy hX hY v w j hx hj a ha
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp ho (c x) hm
  exact ⟨r,hr,hb.trans hs,T.restrict hb,he⟩

end Projected
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.Projected.local_frame
#print axioms KT3.SerreRestriction.Projected.frame_ball
