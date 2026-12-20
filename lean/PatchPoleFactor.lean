import PatchBoundary
import PolarFactor

/-! # Division by the local differential on an arbitrary integration chart -/

open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ScalarExteriorProduct ComplexTangent Bidegree
open KT3.SerreTube KT3.SerreRestriction KT3.Step2Flat

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7800
set_option maxHeartbeats 830000
set_option synthInstance.maxHeartbeats 210000

namespace KT3.ResidueStalks.Patch

variable {X Y : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (Q : ResidueStalks.Patch i bx by') {x : X}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : E ≃L[ℝ] H (q+1+1)) (a : PoleForm hi bx by')

/-- Holomorphic degree is already maximal before wedging with the conormal. -/
theorem coefficient_annihilated (hx : x ∈ Q.U) :
    left (Q.differential x L) (Q.coefficient hi x L a) = 0 := by
  have h := Presentation.Form.point_degree a (Q.poleDisplay hi) (x := x) hx
    (show x ∈ (⊤ : Opens X) from trivial) 0
  exact readAlt_top L (q := q) (k := 2*(q+1)) h (NormalWord.normal_type (Q.gradient x))

/-- The same numerator factorization works on and off the divisor. -/
theorem pole_factor (hx : x ∈ Q.U) (ht : Q.gradient x Q.w ≠ 0) :
    Q.coefficient hi x L a = left (Q.differential x L) (Q.divided hi x L a) := by
  exact factor_normal (n := 2*q+1) _ _ _ (Q.differential_transverse L ht)
    (Q.coefficient_annihilated hi L a hx)

end KT3.ResidueStalks.Patch
#print axioms KT3.ResidueStalks.Patch.coefficient_annihilated
#print axioms KT3.ResidueStalks.Patch.pole_factor
