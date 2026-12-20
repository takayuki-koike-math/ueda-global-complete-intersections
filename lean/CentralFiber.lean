import CentralLeading
import MeasuredReadings

/-! # The central fiber of the tube from the generator, the tangent map and the test form -/
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.Comparison.BaseMap Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection TopSlot ComplexTangent Positivity
open KT3.CanonicalDual KT3.StructureDual KT3.SerreRestriction KT3.SerreTube
open KT3.ResidueStalks.Global (residue)
open KT3.DolbeaultExt
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.LaurentFamily.Transverse
noncomputable section
variable {X Y : TopCat.{0}} [T2Space X] [SecondCountableTopology X] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    {B E : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {y : Y} (D : DisplayRead (line A) B y) (J : DisplayRead (line AX) E (i.val.base y))
    {U : Opens X} (r : (dualPresentation (idealBundle hi bx by')).Frame U) (hr : J.a.val.base ≤ U)

open ANNS.ScalarExteriorProduct KT3.Step2Flat KT3.KahlerOne
open HolBundle.Presentation.Partners


variable [CompactSpace X] [CompactSpace Y] [T2Space Y]
  (gy : Fundamental.Metric by') (hy : gy.Kahler)
  (u : HolOne bx) (v : PoleForm hi bx by') (P : KT3.Normal.Patch Y (q+1))

/-- Coordinate input at the central fiber. Only the value of the residue
on a holomorphic generator is specified. -/
structure Fiber (y : Y) (B E : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] where
  D : DisplayRead (line A) B y
  J : DisplayRead (line AX) E (i.val.base y)
  U : Opens X
  r : (dualPresentation (idealBundle hi bx by')).Frame U
  hr : J.a.val.base ≤ U
  T : KT3.Normal.Trace P E 0 y 0
  e : E
  w : Alg J.a.val.dim
  rule : GeneratorRule hi D J r hr w
  form : T.dw = readAlt J.L 1 w
  horizontal : ∀ b : B, oneToLinear T.dw (DisplayRead.tangent i D J b) = 0
  transverse : oneToLinear T.dw e ≠ 0
  tangential : T.h = DisplayRead.tangent i D J ∘ D.scalarFrame.normalized gy
  product : T.u = wedge (normalQuotient T.dw (numerator hi J r hr v) e)
    (J.scalarFrame.anti (antiForm bx u))

def Fiber.center {P : KT3.Normal.Patch Y (q+1)} {θ : dualCycle by'}
    (hθ : trace hi v = θ.val) (R : Fiber hi gy u v P y B E) :
    Center (V := line A) (antiCycle gy hy (KahlerOne.sections i bx by' u)).val
      θ.val gy P y B E where
  D := R.D.scalarFrame
  T := R.T
  L := DisplayRead.tangent i R.D R.J
  e := R.e
  κ := numerator hi R.J R.r R.hr v
  β := R.J.scalarFrame.anti (antiForm bx u)
  transverse := R.transverse
  tangential := R.tangential
  product := R.product
  trace := by
    intro l
    rw [R.form,← hθ]
    exact leading hi R.D R.J R.r R.hr R.rule v R.e
      (fun b => R.form ▸ R.horizontal b) l
  test := DisplayRead.test_cycle i R.D R.J bx by' u gy hy

end
end KT3.LaurentFamily.Transverse
#print axioms KT3.LaurentFamily.Transverse.Fiber.center
