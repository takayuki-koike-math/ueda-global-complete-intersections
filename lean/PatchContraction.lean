import PatchRule
import CentralTestFirst

/-! # The trace formula at every point from a normalized patch -/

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


namespace KT3.ResidueStalks
open KT3.SerreTube KT3.DolbeaultExt KT3.SerreRestriction KT3.IdealSequence
noncomputable section
variable {X Y : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (P : Patch i bx by') {y : Y} (hy : i.val.base y ∈ P.U)
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : E ≃L[ℝ] H (q+1+1)) (M : B ≃L[ℝ] H (q+1))


open KT3.LaurentFamily.Transverse
open AnalyticGeometry.Adjunction ANNS.ScalarExteriorProduct
namespace Patch

variable [ConnectedSpace Y]


variable [FiniteDimensional ℝ E] (v : PoleForm hi bx by')

abbrev coefficientForm :=
  numerator hi (P.J hy L) (P.poleFrame hi) le_rfl v

def directions :=
  DisplayRead.tangent i (P.D hy M) (P.J hy L)

theorem residue_on_tangents (e : E) (l : Fin (2*q+1) → B) :
    P.coefficientForm hi hy L v (Matrix.vecCons e (P.directions hy L M ∘ l)) =
      P.conormal y (L e) * (P.D hy M).scalarFrame.dual (trace hi v) l := by
  rw [← P.read_normal L y e]
  exact leading hi _ _ _ _ (P.generatorRule hi hy L M) v e
    (P.horizontal_vector hi hy L M) l

theorem quotient_on_tangents (l : Fin (2*q+1) → B) :
    normalQuotient (readAlt L 1 (P.blade y)) (P.coefficientForm hi hy L v) (L.symm P.w)
      (P.directions hy L M ∘ l) = (P.D hy M).scalarFrame.dual (trace hi v) l := by
  rw [normalQuotient,ContinuousAlternatingMap.smul_apply,smul_eq_mul,insertVector_apply]
  refine (congrArg ((oneToLinear (readAlt L 1 (P.blade y)) (L.symm P.w))⁻¹ * ·)
    (P.residue_on_tangents hi hy L M v (L.symm P.w) l)).trans ?_
  rw [← P.read_normal L y (L.symm P.w)]
  exact inv_mul_cancel_left₀ (P.transverse_vector hy L) _

open KT3.KahlerOne KT3.Step2Flat
variable (gy : Fundamental.Metric by') {Q : KT3.Normal.Patch Y (q+1)}
  (T : KT3.Normal.Trace Q E 0 y 0)

def central (hw : T.dw = readAlt L 1 (P.blade y))
    (ht : T.h = P.directions hy L M ∘ (P.D hy M).scalarFrame.normalized gy)
    (u : HolOne bx)
    (hu : T.u = wedge (normalQuotient T.dw (P.coefficientForm hi hy L v) (L.symm P.w))
      ((P.J hy L).scalarFrame.anti (antiForm bx u))) :
    KT3.LaurentFamily.Transverse.Fiber hi gy u v Q y B E where
  D := P.D hy M
  J := P.J hy L
  U := P.U
  r := P.poleFrame hi
  hr := le_rfl
  T := T
  e := L.symm P.w
  w := P.blade y
  rule := P.generatorRule hi hy L M
  form := hw
  horizontal := by rw [hw]; exact P.horizontal_vector hi hy L M
  transverse := by rw [hw]; exact P.transverse_vector hy L
  tangential := ht
  product := hu

def centralTest (hw : T.dw = readAlt L 1 (P.blade y))
    (ht : T.h = P.directions hy L M ∘ (P.D hy M).scalarFrame.normalized gy)
    (u : Anti A) (proj : E →L[ℝ] B) (hproj : ∀ b, proj (P.directions hy L M b) = b)
    (hu : T.u = left (((P.D hy M).scalarFrame.anti u.val).compContinuousLinearMap proj)
      (normalQuotient T.dw (P.coefficientForm hi hy L v) (L.symm P.w))) :
    TestFiber hi gy u v Q y B E where
  D := P.D hy M
  J := P.J hy L
  U := P.U
  r := P.poleFrame hi
  hr := le_rfl
  T := T
  e := L.symm P.w
  w := P.blade y
  rule := P.generatorRule hi hy L M
  form := hw
  horizontal := by rw [hw]; exact P.horizontal_vector hi hy L M
  transverse := by rw [hw]; exact P.transverse_vector hy L
  tangential := ht
  «π» := proj
  lift := hproj
  product := hu

end Patch
end
end KT3.ResidueStalks
#print axioms KT3.ResidueStalks.Patch.residue_on_tangents
#print axioms KT3.ResidueStalks.Patch.quotient_on_tangents
#print axioms KT3.ResidueStalks.Patch.central
#print axioms KT3.ResidueStalks.Patch.centralTest
