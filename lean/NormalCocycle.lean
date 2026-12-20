import ComplexSlope
import SlopeNonzero
import LinearCover
import OrientedCartesianData

/-! # The unitary normal cocycle and the first coefficient of the local equation -/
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


theorem change_self (a : Fin F.count) (y : Y) : F.change a a y = 1 := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  exact congrArg Prod.snd ((F.V a).e.injective (F.change_one a a y).symm)

theorem change_cocycle (hr : F.Rotations) (a b d : Fin F.count)
    (y : Y) (hy : y ∈ F.S a ∩ F.S b) :
    F.change a d y = F.change a b y * F.change b d y := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  rw [mul_comm]
  exact congrArg Prod.snd ((F.V a).e.injective ((F.change_one a d y).symm.trans
    ((F.change_one b d y).trans (hr a b y hy _))))

theorem change_inv (hr : F.Rotations) (a b : Fin F.count)
    (y : Y) (hy : y ∈ F.S a ∩ F.S b) :
    F.change b a y = (F.change a b y)⁻¹ := by
  have h := F.change_cocycle hr a b a y hy
  rw [F.change_self] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem vector_eq_velocity (hl : F.LinearFrames) (y : Y) (z : ℂ) :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    (F.V k).fiberVector y z = F.normalVelocity k y z := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  obtain ⟨L,hL⟩ := hl k
  let B : ℂ →L[ℝ] H (q+1+1) :=
    ((perpendicular (Y := Y) (M := X) gx.nativeMetric (H (q+1)) (i.val.base : Y → X) y).subtype.comp
      (L y).toLinearMap).toContinuousLinearMap
  have he (w : ℂ) : (F.V k).fiberVector y w = B w := by
    rw [AngularFrame.fiberVector,hL]
    rfl
  rw [normalVelocity,(F.V k).velocity_of_linear y B he,he]

theorem velocity_change (hl : F.LinearFrames) (a b : Fin F.count)
    (y : Y) (hy : y ∈ F.S a ∩ F.S b) (z : ℂ) :
    F.normalVelocity b y z = F.change a b y • F.normalVelocity a y z := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  have h : F.normalVelocity b y z = F.normalVelocity a y (z * F.change a b y) := by
    rw [← F.vector_eq_velocity b hl,← F.vector_eq_velocity a hl,
      AngularFrame.fiberVector,AngularFrame.fiberVector,F.rotations hl a b y hy]
  rw [h,F.velocity_linear a y hy.1 (z * _), F.velocity_linear a y hy.1 z,
    smul_smul,mul_comm]

omit [TopologicalSpace Z] in
theorem change_ratio (hl : F.LinearFrames) (a b : Fin F.count)
    (x : Z) (hk : c x ∈ F.S a ∩ F.S b) (hm : i.val.base (c x) ∈ domain Q j) :
    F.change a b (c x) = F.slope b Q j c x 1 / F.slope a Q j c x 1 := by
  apply (eq_div_iff (F.slope_ne a Q j c x hk.1 hm)).mpr
  rw [F.slope_grad a Q j c x hk.1 hm,F.slope_grad b Q j c x hk.2 hm,
    F.velocity_change hl a b (c x) hk,map_smul,smul_eq_mul]

end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.change_cocycle
#print axioms KT3.SerreRestriction.NormalCover.change_inv
#print axioms KT3.SerreRestriction.NormalCover.vector_eq_velocity
#print axioms KT3.SerreRestriction.NormalCover.velocity_change
#print axioms KT3.SerreRestriction.NormalCover.change_ratio
