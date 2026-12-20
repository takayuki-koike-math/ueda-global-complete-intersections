import GeometricTubes
import MeasuredReadings

/-! # The central fiber with the test one-form first for the final tube -/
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
  (u : Anti A) (v : PoleForm hi bx by') (P : KT3.Normal.Patch Y (q+1))

/-- Coordinate input at the central fiber. Only the value of the residue
on a holomorphic generator is specified. -/
structure TestFiber (y : Y) (B E : Type) [NormedAddCommGroup B] [NormedSpace ℝ B]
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
  π : E →L[ℝ] B
  lift : ∀ b, π (DisplayRead.tangent i D J b) = b
  product : T.u = left ((D.scalarFrame.anti u.val).compContinuousLinearMap π)
    (normalQuotient T.dw (numerator hi J r hr v) e)

variable [FiniteDimensional ℝ B]

omit [CompactSpace X] [CompactSpace Y] [T2Space Y] in
theorem test_density {θ : dualCycle by'} (hθ : trace hi v = θ.val)
    (R : TestFiber hi gy u v P y B E) :
    P.theta y = -Serre.Excision.density (E := line A) gy u.val θ.val y := by
  let L := DisplayRead.tangent i R.D R.J
  let Q := normalQuotient R.T.dw (numerator hi R.J R.r R.hr v) R.e
  let β := (R.D.scalarFrame.anti u.val).compContinuousLinearMap R.π
  have h : Q.compContinuousLinearMap L = R.D.scalarFrame.dual θ.val := by
    ext l
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    change normalQuotient _ _ _ (L ∘ l) = _
    rw [normalQuotient,ContinuousAlternatingMap.smul_apply,smul_eq_mul,insertVector_apply]
    have ht : numerator hi R.J R.r R.hr v (Matrix.vecCons R.e (L ∘ l)) =
        oneToLinear R.T.dw R.e * R.D.scalarFrame.dual θ.val l := by
      rw [R.form,← hθ]
      exact leading hi R.D R.J R.r R.hr R.rule v R.e (fun b => R.form ▸ R.horizontal b) l
    exact (congrArg ((oneToLinear R.T.dw R.e)⁻¹ * ·) ht).trans
      (inv_mul_cancel_left₀ R.transverse _)
  have hb : β.compContinuousLinearMap L = R.D.scalarFrame.anti u.val := by
    ext l
    exact congrArg (R.D.scalarFrame.anti u.val) (funext fun j => R.lift (l j))
  have ha := R.T.tangent
  rw [P.restriction,KT3.Normal.Excess.vanish,sub_zero] at ha
  rw [← ha,R.product,R.tangential,← R.D.scalarFrame.density gy u.val θ.val,
    ← R.D.scalarFrame.normalized_apply]
  have hs : left β Q = -wedge Q β := by
    have hg : (-1 : ℝ)^(2*q+1) = -1 := by rw [pow_succ,pow_mul,neg_sq,one_pow,one_pow,one_mul]
    rw [left_eq]
    exact (congrArg (· • wedge Q β) hg).trans (neg_one_smul ℝ _)
  change left β Q (L ∘ R.D.scalarFrame.normalized gy) = _
  rw [hs,ContinuousAlternatingMap.neg_apply]
  exact congrArg Neg.neg (congrArg
    (fun t : Step2Flat.Form B (2*(q+1)) => t (R.D.scalarFrame.normalized gy))
    ((wedge_pullback L Q β).symm.trans (by rw [hb,h])))

end
end KT3.LaurentFamily.Transverse
#print axioms KT3.LaurentFamily.Transverse.test_density
