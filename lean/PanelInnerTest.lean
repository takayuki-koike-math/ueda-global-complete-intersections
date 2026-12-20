import PanelPole
import PanelWindows
import TubeCoordinates

/-! # The positively oriented Stokes test on the inner tube -/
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


variable [SecondCountableTopology X] (gx) (α : Test bx) (a : PoleForm hi bx by')

def innerTest (hs : 0 < s) : PoleChart.TestForm bx (2*(q+1)+1) := by
  let := bx.charted
  let := bx.real ∞
  exact wedgeOne (centers bx) (CompactExhaustion.choice X) (scalarForm (centers bx) α)
    (ANNS.ManifoldExteriorDerivative.coordinate_smooth (centers bx) α)
    (PoleChart.extension hi gx a hs)

variable {gx}
theorem inner_param (hs : 0 < s) (hr : s < P.radius) (p : Y × ℝ) :
    letI := bx.charted
    letI := bx.real ∞
    let c := (centers bx).chart (P.faceIndex p)
    coordinate c (scalarForm (centers bx) (innerTest gx α a hs).val) (c (P.param s p))
      (orient .inside (P.unsigned s p)) = P.innerDensity a (P.coeff α) s p := by
  let := bx.charted
  let := bx.real ∞
  intro c
  let B := P.atBase p.1
  let z := (P.lift p.1,s • dir p.2)
  have he := P.extension_param a hs hr p.1 p.2
  change coordinate c (scalarForm (centers bx) (PoleChart.extension hi gx a hs).val)
    (c (P.param s p)) = B.D.pole hi a z at he
  unfold innerTest
  dsimp only [c] at he ⊢
  rw [coordinate_wedgeOne,he,orient_inside]
  have hv : B.D.speed s (P.lift p.1) p.2 = s • B.D.vertical z (Complex.I * dir p.2) :=
    map_smul _ _ _
  change _ = left (P.coeff α (P.C.first p.1) z) (B.D.pole hi a z)
    (Matrix.vecCons (B.D.speed s (P.lift p.1) p.2) (B.D.h z))
  rw [hv]
  rfl

end Panels
end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.Panels.inner_param
