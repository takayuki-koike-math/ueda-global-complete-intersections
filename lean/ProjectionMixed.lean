import ProjectionCenter
import MixedSection

/-! # The single global test for the connection on every small tube -/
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

variable [T2Space Y] (gy : Fundamental.Metric by') (v : Space gy)

abbrev connection :
    letI := bx.charted
    Space gy →ₗ[ℝ] Section (E := H (q+1+1)) (M := X) 1 :=
  extend hi gx by' (mixedSpace gy)

theorem connection_smooth (j : letI := bx.charted; (centers bx).Index) :
    letI := bx.charted
    let c := (centers bx).chart j
    ContDiffOn ℝ ∞ (coordinate c (connection hi gx gy v)) c.target :=
  smooth hi gx by' (mixedSpace gy) (mixedSpace_smooth gy) v j

theorem connection_eq {x : X} (hx : radius hi gx by' x ≤ bound hi gx by' / 2) :
    letI := bx.charted
    letI := by'.charted
    connection hi gx gy v x =
      sectionPullback (V := H (q+1+1)) (projection hi gx by') (mixedSpace gy v) x :=
  eq hi gx by' (mixedSpace gy) v hx

abbrev mixedTest : NormalCover.Panels.Test bx :=
  test hi gx by' (mixedSpace gy) (mixedSpace_smooth gy) v

theorem mixedTest_eq :
    letI := bx.charted
    letI := bx.real ∞
    scalarForm (centers bx) (mixedTest hi gx gy v) = connection hi gx gy v :=
  test_eq hi gx by' (mixedSpace gy) (mixedSpace_smooth gy) v

end Projected

namespace NormalCover
namespace Panels
variable {hi gx} {F : NormalCover hi gx by'} {gy : Fundamental.Metric by'}
    (P : Panels F gy)

theorem projected_hol (v : HolOne by') :
    P.ProjectedAtZero (Projected.test hi gx by' (mixed by') (mixed_smooth by') v) v := by
  let := by'.charted
  intro y
  let B := P.atBase y
  let h := B.center_mem (P.lift y)
  let L := linear B.Q B.j (i.val.base y)
  let M := ContinuousLinearEquiv.refl ℝ (H (q+1))
  exact (P.projected_center (mixed by') (mixed_smooth by') v y).trans
    (congrArg (fun (w : Step2Flat.Form (H (q+1)) 1) =>
      w.compContinuousLinearMap (B.Q.project h.2 L M (projection hi gx by')))
      (mixed_patch by' v B.Q h.2))

theorem projected_mixed [T2Space Y] (v : Space gy) :
    P.ProjectedAtZero (Projected.mixedTest hi gx gy v) (holomorphic gy v) := by
  let := by'.charted
  intro y
  let B := P.atBase y
  let h := B.center_mem (P.lift y)
  let L := linear B.Q B.j (i.val.base y)
  let M := ContinuousLinearEquiv.refl ℝ (H (q+1))
  exact (P.projected_center (mixedSpace gy) (mixedSpace_smooth gy) v y).trans
    (congrArg (fun (w : Step2Flat.Form (H (q+1)) 1) =>
      w.compContinuousLinearMap (B.Q.project h.2 L M (projection hi gx by')))
      (mixed_patch by' (holomorphic gy v) B.Q h.2))

end Panels
end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.NormalCover.Panels.projected_hol
#print axioms KT3.SerreRestriction.NormalCover.Panels.projected_mixed
#print axioms KT3.SerreRestriction.Projected.connection
#print axioms KT3.SerreRestriction.Projected.connection_smooth
#print axioms KT3.SerreRestriction.Projected.connection_eq
#print axioms KT3.SerreRestriction.Projected.mixedTest
#print axioms KT3.SerreRestriction.Projected.mixedTest_eq
