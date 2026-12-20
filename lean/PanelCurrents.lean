import PanelFaceCover

/-! # Stokes boundary currents as angular integrals over the chosen panels -/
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


open ANNS.ManifoldSimplexCurrents ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
variable (hs : 0 < s) (hr : s < P.radius)
    [MeasurableSpace Y] [BorelSpace Y]

theorem outer_current_prod
    (f : TubeTest (P.outerTube hs hr).C (P.outerTube hs hr).K (2*(q+1)+1)) :
    let D := P.outerTube hs hr
    D.D.boundaryCurrent D.C D.K f =
      ∫ p, coordinate (D.C.chart (P.faceIndex p)) (scalarForm D.C f.val)
        (D.C.chart (P.faceIndex p) (P.param s p))
        (Face.orient .outside (P.unsigned s p)) ∂LocalDisk.periodMeasure (HodgeVolume.dV gy) := by
  let D := P.outerTube hs hr
  exact ((P.outerCover hs hr).integral D.K f).2

theorem outer_current
    (f : TubeTest (P.outerTube hs hr).C (P.outerTube hs hr).K (2*(q+1)+1)) :
    let D := P.outerTube hs hr
    D.D.boundaryCurrent D.C D.K f =
      ∫ y, ∫ l in Icc (0:ℝ) (2*Real.pi),
        coordinate (D.C.chart (P.faceIndex (y,l))) (scalarForm D.C f.val)
        (D.C.chart (P.faceIndex (y,l)) (P.param s (y,l)))
        (Face.orient .outside (P.unsigned s (y,l))) ∂volume ∂HodgeVolume.dV gy := by
  let D := P.outerTube hs hr
  have hc := (P.outerCover hs hr).integral D.K f
  rw [angular_seam]
  exact hc.2.trans (integral_prod _ hc.1)

theorem inner_current_prod
    (f : TubeTest (P.innerTube hs hr).C (P.innerTube hs hr).K (2*(q+1)+1)) :
    let D := P.innerTube hs hr
    D.D.boundaryCurrent D.C D.K f =
      ∫ p, coordinate (D.C.chart (P.faceIndex p)) (scalarForm D.C f.val)
        (D.C.chart (P.faceIndex p) (P.param s p))
        (Face.orient .inside (P.unsigned s p)) ∂LocalDisk.periodMeasure (HodgeVolume.dV gy) := by
  let D := P.innerTube hs hr
  let : CompactSpace D.M := (inferInstance : CompactSpace X)
  exact ((P.innerCover hs hr).integral D.K f).2

theorem inner_current
    (f : TubeTest (P.innerTube hs hr).C (P.innerTube hs hr).K (2*(q+1)+1)) :
    let D := P.innerTube hs hr
    D.D.boundaryCurrent D.C D.K f =
      ∫ y, ∫ l in Icc (0:ℝ) (2*Real.pi),
        coordinate (D.C.chart (P.faceIndex (y,l))) (scalarForm D.C f.val)
        (D.C.chart (P.faceIndex (y,l)) (P.param s (y,l)))
        (Face.orient .inside (P.unsigned s (y,l))) ∂volume ∂HodgeVolume.dV gy := by
  let D := P.innerTube hs hr
  let : CompactSpace D.M := (inferInstance : CompactSpace X)
  have hc := (P.innerCover hs hr).integral D.K f
  rw [angular_seam]
  exact hc.2.trans (integral_prod _ hc.1)

end Panels
end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.NormalCover.Panels.outer_current_prod
#print axioms KT3.SerreRestriction.NormalCover.Panels.inner_current_prod
#print axioms KT3.SerreRestriction.NormalCover.Panels.outer_current
#print axioms KT3.SerreRestriction.NormalCover.Panels.inner_current
