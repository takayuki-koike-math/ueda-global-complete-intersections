import TransversePoint
import CentralTest

/-! # Computation of the numerator on a transverse vector and tangential arguments -/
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

def source := (J.poleDisplay r hr).val
def target := (evaluation (line A).data).display D.scalarFrame.a.val

def matrix := Jacobian.hol (Display.along i.val.base D.a.val J.a.val) (D.a.val.e y)

def numerator (v : PoleForm hi bx by') :=
  readAlt J.L (2*(q+1)) (Presentation.Form.point v (source hi J r hr) (i.val.base y) 0)

omit [T2Space X] [SecondCountableTopology X] [ConnectedSpace Y] [FiniteDimensional ℝ E] in
theorem pull_tangent (k : ℕ) (w : Alg J.a.val.dim) (l : Fin k → B) :
    readAlt J.L k w (DisplayRead.tangent i D J ∘ l) =
      readAlt D.L k (back (matrix D J) w) l := by
  simp only [readAlt,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def,matrix,Jacobian.hol,← Frame.realize_pull]
  exact congrArg _ (funext fun j => DisplayRead.tangent_apply i D J (l j))

/-- Only the value of the sheaf map on one holomorphic generator is needed.
The coefficient of the arbitrary smooth form does not occur here. -/
def GeneratorRule (w : Alg J.a.val.dim) : Prop :=
  ofType 1 0 w ∧
  ∃ γ : Alg J.a.val.dim,
    monomial (fullIndex J.a.val.dim) (emptyIndex J.a.val.dim) = w * γ ∧
    Presentation.Form.point (generatorImage hi (source hi J r hr)) (target D) y 0 =
      back (matrix D J) γ

theorem left_transverse {k : ℕ} (a : Step2Flat.Form E 1) (g : Step2Flat.Form E k)
    (e : E) (p : Fin k → E) (hp : ∀ j, oneToLinear a (p j) = 0) :
    left a g (Matrix.vecCons e p) = oneToLinear a e * g p := by
  have hz : (0 : Fin (k+1)).removeNth (Matrix.vecCons e p) = p := rfl
  rw [KT3.Normal.left_sum,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,Matrix.cons_val_zero,hz]
  simp only [Matrix.cons_val_succ,hp,zero_mul,mul_zero,Finset.sum_const_zero,add_zero]

theorem leading {w : Alg J.a.val.dim} (h : GeneratorRule hi D J r hr w)
    (v : PoleForm hi bx by') (e : E)
    (ht : ∀ b : B, oneToLinear (readAlt J.L 1 w) (DisplayRead.tangent i D J b) = 0)
    (l : Fin (2*q+1) → B) :
    numerator hi J r hr v (Matrix.vecCons e (DisplayRead.tangent i D J ∘ l)) =
      oneToLinear (readAlt J.L 1 w) e * D.scalarFrame.dual (trace hi v) l := by
  obtain ⟨hw,γ,hg,hγ⟩ := h
  obtain ⟨β,hv,htr⟩ := smooth_point hi (source hi J r hr) (target D) v
    (y := y) J.base D.base
  have hk : numerator hi J r hr v =
      left (readAlt J.L 1 w) (readAlt J.L (2*q+1) (γ*β)) := by
    unfold numerator
    rw [hv]
    change readAlt J.L (2*q+1+1)
      (monomial (fullIndex J.a.val.dim) (emptyIndex J.a.val.dim) * β) = _
    rw [hg,mul_assoc,readAlt_one_form J.L _ hw rfl]
  have hr' : D.scalarFrame.dual (trace hi v) l =
      readAlt J.L (2*q+1) (γ*β) (DisplayRead.tangent i D J ∘ l) := by
    rw [pull_tangent D J,map_mul,← hγ]
    exact congrArg (fun t => readAlt D.L (2*q+1) t l) htr
  rw [hk,hr']
  exact left_transverse _ _ _ _ (fun j => ht (l j))

end
end KT3.LaurentFamily.Transverse
#print axioms KT3.LaurentFamily.Transverse.pull_tangent
#print axioms KT3.LaurentFamily.Transverse.leading
