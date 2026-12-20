import PoleExtension

/-! # The cut-off form in a panel at strictly positive radius -/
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
    [SecondCountableTopology X] [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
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


omit [SecondCountableTopology X] in
theorem param_radius (hs : 0 ≤ s) (hr : s < P.radius) (p : Y × ℝ) :
    SerreRestriction.radius hi gx by' (P.param s p) = s := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  rw [P.param_eq]
  exact P.frame.radius (metricTube hi gx by') hs (hr.trans_le P.bound_le).le p

theorem extension_param (a : PoleForm hi bx by') (hs : 0 < s) (hr : s < P.radius)
    (y : Y) (t : ℝ) :
    letI := bx.charted
    letI := bx.real ∞
    let B := P.atBase y
    let c := (centers bx).chart B.j
    coordinate c (scalarForm (centers bx) (PoleChart.extension hi gx a hs).val)
      (c (P.param s (y,t))) = B.D.pole hi a (P.lift y,s • dir t) :=
  PoleChart.extension_at hi gx a hs (P.atBase y).Q (P.atBase y).j
    (P.param_domain hs.le hr (y,t)).1 (P.param_radius hs.le hr (y,t)).ge

end Panels
end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.NormalCover.Panels.param_radius
#print axioms KT3.SerreRestriction.NormalCover.Panels.extension_param
