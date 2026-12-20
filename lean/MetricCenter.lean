import MetricDisk
import ChosenPolar

/-! # Reading the central fiber by the normal exponential and the residue patch -/

open CategoryTheory TopologicalSpace Opposite Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent.Frame RankDescent
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection Bidegree.FiberHodge
open ComplexTangent Atlas
open scoped TensorProduct Classical Topology
open KT3.CanonicalDual KT3.StructureDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7800
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000


namespace KT3.SerreRestriction
open KT3.ResidueStalks
open KT3.SerreTube KT3.DolbeaultExt KT3.SerreRestriction KT3.IdealSequence
noncomputable section
variable {X Y : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    [CompactSpace X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    (gx : Fundamental.Metric bx) (gy : Fundamental.Metric by')
    (a : PoleForm hi bx by') (Q : KT3.Normal.Patch Y (q+1)) (y : Y)

open KT3.LaurentFamily.Transverse
open AnalyticGeometry.Adjunction ANNS.ScalarExteriorProduct
open KT3.KahlerOne KT3.Step2Flat

structure CenterChart where
  P : ResidueStalks.Patch i bx by'
  mem : i.val.base y ∈ P.U
  L : H (q+1+1) ≃L[ℝ] H (q+1+1)
  M : H (q+1) ≃L[ℝ] H (q+1)
  T : KT3.Normal.Trace Q (H (q+1+1)) 0 y 0
  form : T.dw = readAlt L 1 (P.blade y)
  tangential : T.h = P.directions mem L M ∘ (P.D mem M).scalarFrame.normalized gy

variable {gy Q y} (R : CenterChart (bx := bx) (i := i) gy Q y)

def CenterChart.normal :=
  normalQuotient R.T.dw (R.P.coefficientForm hi R.mem R.L a) (R.L.symm R.P.w)

def CenterChart.last (u : HolOne bx) : Prop :=
  R.T.u = wedge (R.normal hi a)
    ((R.P.J R.mem R.L).scalarFrame.anti (antiForm bx u))

def CenterChart.proj :=
  R.P.project R.mem R.L R.M (projection hi gx by')

def CenterChart.test (u : Anti A) : Prop :=
  R.T.u = left (((R.P.D R.mem R.M).scalarFrame.anti u.val).compContinuousLinearMap
    (R.proj hi gx)) (R.normal hi a)

def CenterChart.fiber (u : HolOne bx) (h : R.last hi a u) :
    KT3.LaurentFamily.Transverse.Fiber hi gy u a Q y (H (q+1)) (H (q+1+1)) :=
  R.P.central hi R.mem R.L R.M a gy R.T R.form R.tangential u h

def CenterChart.first (u : Anti A) (h : R.test hi gx a u) :
    TestFiber hi gy u a Q y (H (q+1)) (H (q+1+1)) :=
  R.P.centralTest hi R.mem R.L R.M a gy R.T R.form R.tangential u
    (R.proj hi gx) (R.P.project_left hi R.mem R.L R.M _
      (projection_smooth hi gx by' y) (projection_image hi gx by')) h

end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.CenterChart.fiber
#print axioms KT3.SerreRestriction.CenterChart.first
