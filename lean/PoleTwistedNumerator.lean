import PoleScalarReading
import TwistedStep

/-! # The twisted differential equation before division by the pole

A harmonic parameter acts by left wedge with its conjugate. The subtraction
of the holomorphic component leaves this product unchanged in top
holomorphic degree. No differential equation on real forms is assumed.
-/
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
    [SecondCountableTopology X] [T2Space X] [CompactSpace X]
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

open Bidegree.WithFrame
variable (hg : gx.Kahler) {V : Type} [AddCommGroup V] [Module ℂ V]
  (lift : V →ₗ[ℂ] HolOne bx) (v : V)

omit [SecondCountableTopology X] in
theorem sectionMap_eq (w : HolOne bx) :
    AntiParameter.sectionMap gx hg w = antiForm bx w :=
  antiCycle_val gx hg w

theorem wedge_point (hx : x ∈ Q.U) :
    Presentation.Form.point
      ((AntiParameter.ofKahler (idealBundle hi bx by') gx hg lift).wedge (q+1+1) q v a)
      (Q.poleDisplay hi) x 0 =
      Presentation.Form.point (antiForm bx (lift v)) Q.ambientScalar x 0 *
        Presentation.Form.point a (Q.poleDisplay hi) x 0 := by
  rw [Presentation.Form.point_eq _ (Q.poleDisplay hi) le_top hx,
    Presentation.Form.point_eq _ Q.ambientScalar le_top hx,
    Presentation.Form.point_eq a (Q.poleDisplay hi) le_top hx]
  rw [← sectionMap_eq gx hg (lift v)]
  let u : Local Q.ambientScalar.domain :=
    (AntiParameter.sectionMap gx hg (lift v)).val ⟨Q.ambientScalar,le_top⟩ 0
  let b : Local Q.ambientScalar.domain := a.val (poleD hi Q) 0
  exact Bidegree.WithFrame.Connection.wedge_eval u b (bx.coord Q.q x)

theorem numerator_deriv (hx : x ∈ domain Q j) :
    extDeriv (numerator hi Q j a) (chosen bx j x) =
      readAlt (linear Q j x) (2*(q+1)+1)
        (Presentation.Form.point
          ((dualPresentation (idealBundle hi bx by')).dbar ⊤ (q+1+1) q a) (Q.poleDisplay hi) x 0) := by
  have h : a.val (poleD hi Q) 0 ∈ Bidegree.forms (Bidegree.Scalar (Q.poleDisplay hi).domain)
      (q+1+1) (q+1+1) q := Presentation.Form.degree a (Q.poleDisplay hi) le_top 0
  have hz : φ Q j (chosen bx j x) ∈ (Q.poleDisplay hi).domain :=
    (Q.poleDisplay hi).to_domain (memT Q j hx).2
  rw [numerator,pullLocal_top _ h ((smooth Q j).contDiffAt ((openT Q j).mem_nhds (memT Q j hx))) hz,
    pullLocal_value _ _ _ (derivative Q j hx),
    Presentation.Form.point_eq _ (Q.poleDisplay hi) le_top hx.2]
  unfold φ
  rw [Function.comp_apply,(chosen bx j).left_inv hx.1]
  rfl

variable (ha : (dualPresentation (idealBundle hi bx by')).dbar ⊤ (q+1+1) q a =
    (AntiParameter.ofKahler (idealBundle hi bx by') gx hg lift).wedge (q+1+1) q v a)

include ha in
theorem twisted_at (hx : x ∈ domain Q j) :
    letI := bx.charted
    covariant (-(coordinate (chosen bx j) (mixed bx (lift v))))
      (numerator hi Q j a) (chosen bx j x) = 0 := by
  let := bx.charted
  have h₁ := Presentation.Form.point_degree a (Q.poleDisplay hi)
    (x := x) hx.2 (show x ∈ (⊤ : Opens X) from trivial) 0
  have h₂ := Presentation.Form.point_degree (antiForm bx (lift v)) Q.ambientScalar
    (x := x) hx.2 (show x ∈ (⊤ : Opens X) from trivial) 0
  have h₃ := Presentation.Form.point_degree (KahlerOne.cycle bx (lift v)).val Q.ambientScalar
    (x := x) hx.2 (show x ∈ (⊤ : Opens X) from trivial) 0
  rw [covariant_apply,numerator_deriv hi Q j a hx,ha,wedge_point hi gx Q a hg lift v hx.2,
    Pi.neg_apply,mixed_coordinate Q j (lift v) hx,numerator_at hi Q j a hx,
    neg_sub,sub_eq_add_neg,left_add_one]
  rw [readAlt_one_form _ _ h₂ rfl,readAlt_top _ h₁ h₃,zero_add]
  simp only [left_eq,← wedgeCLM_apply,map_neg,smul_neg,add_neg_cancel]

include ha in
theorem twisted_numerator (hz : z ∈ T Q j) :
    letI := bx.charted
    covariant (-(coordinate (chosen bx j) (mixed bx (lift v)))) (numerator hi Q j a) z = 0 := by
  let := bx.charted
  have hx : (chosen bx j).symm z ∈ domain Q j := ⟨(chosen bx j).map_target hz.1,hz.2⟩
  have h := twisted_at hi gx Q j a hg lift v ha hx
  rw [(chosen bx j).right_inv hz.1] at h
  exact h

end PoleChart
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.PoleChart.sectionMap_eq
#print axioms KT3.SerreRestriction.PoleChart.wedge_point
#print axioms KT3.SerreRestriction.PoleChart.numerator_deriv
#print axioms KT3.SerreRestriction.PoleChart.twisted_at
#print axioms KT3.SerreRestriction.PoleChart.twisted_numerator
