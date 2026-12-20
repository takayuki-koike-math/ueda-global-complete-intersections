import PanelCurrents
import PanelInnerTest
import PanelOuter

/-! # The selected integrals are the boundary currents in Stokes' theorem -/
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


open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite


variable [SecondCountableTopology X] [MeasurableSpace Y] [BorelSpace Y]
    (a : PoleForm hi bx by') (u : HolOne bx) (α : Test bx)
    (hs : 0 < s) (hr : s < P.radius)

theorem outer_boundary :
    let D := P.outerTube hs hr
    D.D.boundaryCurrent D.C D.K (PoleChart.outer hi gx a u hs) =
      ∫ p, P.outerDensity a u s p ∂LocalDisk.periodMeasure (HodgeVolume.dV gy) := by
  refine (P.outer_current_prod hs hr _).trans ?_
  exact integral_congr_ae (Eventually.of_forall fun p => P.outer_oriented a u hs hr p.1 p.2)

theorem inner_boundary :
    let D := P.innerTube hs hr
    D.D.boundaryCurrent D.C D.K (innerTest gx α a hs) =
      ∫ p, P.innerDensity a (P.coeff α) s p ∂LocalDisk.periodMeasure (HodgeVolume.dV gy) := by
  refine (P.inner_current_prod hs hr _).trans ?_
  exact integral_congr_ae (Eventually.of_forall fun p => P.inner_param α a hs hr p)

theorem outer_stokes :
    let D := P.outerTube hs hr
    D.D.current D.C D.K (testDCLM D.C D.K (PoleChart.outer hi gx a u hs)) =
      ∫ p, P.outerDensity a u s p ∂LocalDisk.periodMeasure (HodgeVolume.dV gy) := by
  intro D
  exact (D.D.stokes D.C D.K _).trans (P.outer_boundary a u hs hr)

theorem inner_stokes :
    let D := P.innerTube hs hr
    D.D.current D.C D.K (testDCLM D.C D.K (innerTest gx α a hs)) =
      ∫ p, P.innerDensity a (P.coeff α) s p ∂LocalDisk.periodMeasure (HodgeVolume.dV gy) := by
  intro D
  exact (D.D.stokes D.C D.K _).trans (P.inner_boundary a α hs hr)

end Panels
end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.Panels.outer_boundary
#print axioms KT3.SerreRestriction.NormalCover.Panels.inner_boundary
#print axioms KT3.SerreRestriction.NormalCover.Panels.outer_stokes
#print axioms KT3.SerreRestriction.NormalCover.Panels.inner_stokes
