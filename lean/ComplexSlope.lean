import TransverseSign
import HermitianNormalLinear
import OrientedSlope

/-! # Positive Hermitian normal coordinates have complex-linear first jet -/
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
    [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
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
variable {hi gx} (F : NormalCover hi gx by') (k : Fin F.count)
    (Q : ResidueStalks.Patch i bx by') (j : letI := bx.charted; (centers bx).Index)
    {Z : Type} [TopologicalSpace Z] (c : Z → Y) {R : ℝ}


open scoped ComplexConjugate

theorem velocity_linear (y : Y) (hk : y ∈ F.S k) (z : ℂ) :
    F.normalVelocity k y z = z • F.normalVelocity k y 1 := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let V := F.V k
  let p := F.point k
  have D := F.oriented k
  have hs := D.smooth y hk 0 (norm_zero.trans_lt F.pos)
  have hh := D.positive (y,0) hk (norm_zero.trans_lt F.pos)
  have hc : ContinuousAt (fun w => V.exponentialMap (y,w)) 0 :=
    hs.continuousAt.comp (f := fun w => (y,w)) (continuousAt_const.prodMk_nhds continuousAt_id)
  have ha : i.val.base y ∈ (bx.coord (i.val.base p)).source := by
    rw [← V.exponentialMap_zero y]
    exact hh.1
  rcases (embedded hi).normal_linear_classify by' gx y (F.normalVelocity k y)
    (F.velocity_mem k y hk) (F.velocity_norm k y hk) with h|h
  · exact h z
  · exact (transverse_sign by' bx p y V.exponentialMap (embedded hi).immersion.regular
      (D.sub hk) ha V.exponentialMap_zero hc (F.normalVelocity k y)
      (V.velocity_hasFDerivAt y (D.regular y hk 0) hs)
      (hh.2.1.differentiableAt one_ne_zero) hh.2.2 h).elim

omit [TopologicalSpace Z] in
theorem slope_complex (x : Z) (hk : c x ∈ F.S k)
    (hm : i.val.base (c x) ∈ domain Q j) (z : ℂ) :
    F.slope k Q j c x z = F.slope k Q j c x 1 * z := by
  rw [F.slope_grad k Q j c x hk hm z,F.slope_grad k Q j c x hk hm 1,
    F.velocity_linear k (c x) hk z,map_smul,smul_eq_mul,mul_comm]

end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.velocity_linear
#print axioms KT3.SerreRestriction.NormalCover.slope_complex
