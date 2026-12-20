import PoleBranches
import MixedSection

/-! # Reading the scalar gauge in the same coordinates as the numerator -/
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
    [CompactSpace X]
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

open ScalarSection
variable {p r : ℕ}

omit [CompactSpace X] in
theorem scalar_point (u : (Forms AX).Form ⊤ p r) (hx : x ∈ Q.U) :
    Presentation.Form.point u (display bx Q.q).val x 0 =
      Presentation.Form.point u Q.ambientScalar x 0 := by
  have hm : x ∈ (display bx Q.q).val.base := Q.sourceX hx
  have h := DolbeaultPull.read_change u (display bx Q.q).val Q.ambientScalar hm hx (by trivial)
  have h' := DolbeaultPull.read_change u Q.ambientScalar Q.ambientScalar hx hx (by trivial)
  exact h.trans h'.symm

theorem scalar_coordinate (u : (Forms AX).Form ⊤ p r) (hx : x ∈ domain Q j) :
    letI := bx.charted
    coordinate (chosen bx j) (ScalarSection.realize bx u) (chosen bx j x) =
      readAlt (linear Q j x) 1 (Presentation.Form.point u Q.ambientScalar x 0) := by
  let := bx.charted
  let := bx.real ∞
  let c := chosen bx j
  have ht : c x ∈ c.target := c.map_source hx.1
  have hs : c.symm (c x) ∈ (bx.coord Q.q).source :=
    Set.mem_of_eq_of_mem (c.left_inv hx.1) (Q.sourceX hx.2)
  have h := pullback_chart (bx.coord Q.q) (smooth_coord bx Q.q) c.symm
    (ScalarSection.realize bx u) hs
    ((chart_mdifferentiable c (chart_mem bx j)).mdifferentiableAt_symm ht)
  change coordinate c (ScalarSection.realize bx u) (c x) =
    (coordinate (bx.coord Q.q) (ScalarSection.realize bx u)
      (bx.coord Q.q (c.symm (c x)))).compContinuousLinearMap (fderiv ℝ (φ Q j) (c x)) at h
  rw [c.left_inv hx.1,at_point bx u Q.q (Q.sourceX hx.2),scalar_point Q u hx.2,
    derivative Q j hx] at h
  exact h

theorem mixed_coordinate (w : HolOne bx) (hx : x ∈ domain Q j) :
    letI := bx.charted
    coordinate (chosen bx j) (mixed bx w) (chosen bx j x) =
      readAlt (linear Q j x) 1 (Presentation.Form.point (antiForm bx w) Q.ambientScalar x 0) -
      readAlt (linear Q j x) 1
        (Presentation.Form.point (KahlerOne.cycle bx w).val Q.ambientScalar x 0) := by
  let := bx.charted
  exact congrArg₂ (· - ·) (scalar_coordinate Q j (antiForm bx w) hx)
    (scalar_coordinate Q j (KahlerOne.cycle bx w).val hx)

variable [T2Space X] [SecondCountableTopology X] (a : PoleForm hi bx by')

theorem numerator_at (hx : x ∈ domain Q j) :
    numerator hi Q j a (chosen bx j x) =
      readAlt (linear Q j x) (2*(q+1))
        (Presentation.Form.point a (Q.poleDisplay hi) x 0) := by
  rw [numerator,pullLocal_value _ _ _ (derivative Q j hx),
    Presentation.Form.point_eq a (Q.poleDisplay hi) le_top hx.2]
  unfold φ
  rw [Function.comp_apply,(chosen bx j).left_inv hx.1]
  rfl

end PoleChart
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.PoleChart.scalar_point
#print axioms KT3.SerreRestriction.PoleChart.scalar_coordinate
#print axioms KT3.SerreRestriction.PoleChart.mixed_coordinate
#print axioms KT3.SerreRestriction.PoleChart.numerator_at
