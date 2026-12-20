import PanelAnti
import PanelPole
import FaceSignedBasis
import TubeCoordinates

/-! # Identification of the exterior form with the selected boundary density -/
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
    [SecondCountableTopology X] [T2Space X] [CompactSpace X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes


open KT3.Normal MovingChart

open ANNS.ChapterIII ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
namespace PoleChart
open NormalCover ANNS.ChartTangentMaps
variable (Q R : ResidueStalks.Patch i bx by') (j k : chartIndex bx)
  {x : X} {z : H (q+1+1)}
variable (a : PoleForm hi bx by')

variable (u : HolOne bx) {s : ℝ}

/-- Wedge the cut-off polar coefficient with the conjugate one-form.
The coefficient degree is even, so the order of factors agrees with the
usual pole-first expression. -/
def outer (hs : 0 < s) : TestForm bx (2*(q+1)+1) := by
  let := bx.charted
  let := bx.real ∞
  exact wedgeOne (centers bx) (CompactExhaustion.choice X)
    (scalarForm (centers bx) (anti hi u by').val)
    (ANNS.ManifoldExteriorDerivative.coordinate_smooth (centers bx) (anti hi u by').val)
    (extension hi gx a hs)

theorem outer_coordinate (hs : 0 < s) (j : chartIndex bx) (z : H (q+1+1)) :
    letI := bx.charted
    letI := bx.real ∞
    let c := (centers bx).chart j
    coordinate c (scalarForm (centers bx) (outer hi gx a u hs).val) z =
      wedge (coordinate c (scalarForm (centers bx) (extension hi gx a hs).val) z)
        (coordinate c (scalarForm (centers bx) (anti hi u by').val) z) := by
  let := bx.charted
  let := bx.real ∞
  dsimp only [outer]
  rw [coordinate_wedgeOne,left_eq,pow_mul]
  norm_num

theorem outer_at (a : PoleForm hi bx by') (u : HolOne bx) (hs : 0 < s)
    (Q : ResidueStalks.Patch i bx by') (j : chartIndex bx)
    (hx : x ∈ domain Q j) (hρ : s ≤ radius hi gx by' x) :
    letI := bx.charted
    letI := bx.real ∞
    let c := (centers bx).chart j
    coordinate c (scalarForm (centers bx) (outer hi gx a u hs).val) (c x) =
      wedge ((Atlas.extend (eqn Q.a) x)⁻¹ • Q.coefficient hi x (linear Q j x) a)
        (Q.ambientAnti x (linear Q j x) u) := by
  let := bx.charted
  let := bx.real ∞
  dsimp only
  rw [outer_coordinate,extension_at hi gx a hs Q j hx hρ,anti_at hi u Q j hx]

end PoleChart



namespace NormalCover
variable {hi gx} (F : NormalCover hi gx by')

open Set ANNS.FiberRotation
variable (gy : Fundamental.Metric by')


open MeasureTheory
namespace Panels
variable {F gy} (P : Panels F gy)
open KT3.SerreTube.Face ANNS.ChapterIII
variable {s : ℝ}



variable (a : PoleForm hi bx by') (u : HolOne bx)

theorem outer_param (hs : 0 < s) (hr : s < P.radius) (y : Y) (t : ℝ) :
    letI := bx.charted
    letI := bx.real ∞
    let B := P.atBase y
    let c := (centers bx).chart B.j
    coordinate c (scalarForm (centers bx) (PoleChart.outer hi gx a u hs).val)
      (c (P.param s (y,t)))
      (Matrix.vecCons (-B.D.speed s (P.lift y) t) (B.D.h (P.lift y,s • dir t))) =
        P.outerDensity a u s (y,t) := by
  let := bx.charted
  let := bx.real ∞
  dsimp only
  rw [PoleChart.outer_coordinate,P.extension_param a hs hr y t,
    PoleChart.anti_at hi u _ _ (P.param_domain hs.le hr (y,t)).1]
  rfl

theorem outer_oriented (hs : 0 < s) (hr : s < P.radius) (y : Y) (t : ℝ) :
    letI := bx.charted
    letI := bx.real ∞
    let B := P.atBase y
    let c := (centers bx).chart B.j
    let p := (P.lift y,s • dir t)
    coordinate c (scalarForm (centers bx) (PoleChart.outer hi gx a u hs).val)
      (c (P.param s (y,t)))
      (orient .outside (Matrix.vecCons (s • B.D.vertical p (Complex.I * dir t)) (B.D.h p))) =
        P.outerDensity a u s (y,t) := by
  let := bx.charted
  let := bx.real ∞
  dsimp only
  rw [orient_outside, ← map_smul]
  exact P.outer_param a u hs hr y t

end Panels
end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.NormalCover.Panels.outer_param
#print axioms KT3.SerreRestriction.NormalCover.Panels.outer_oriented
#print axioms KT3.SerreRestriction.PoleChart.outer
#print axioms KT3.SerreRestriction.PoleChart.outer_coordinate
#print axioms KT3.SerreRestriction.PoleChart.outer_at
