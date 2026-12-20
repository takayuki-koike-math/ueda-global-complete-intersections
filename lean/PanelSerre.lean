import PanelCenterEvaluation
import PanelOneForm

/-! # From the actual pole on a normal panel to the global Serre pairing -/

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
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} {hi : ClosedEmbedding.Presentation i}
    {gx : Fundamental.Metric bx}
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
open ANNS LaurentFamily KT3.Normal MovingChart Set Function

namespace NormalCover
open LaurentFamily.Transverse ANNS.ChapterIII
variable [SecondCountableTopology X]
    {F : NormalCover hi gx by'} {gy : Fundamental.Metric by'}
    (a : PoleForm hi bx by') (u : HolOne bx)

/-- Pointwise central value for every compact panel, including its boundary. -/
theorem Panel.outer_center (B : Panel F gy) (x : B.K) :
    (B.D.exterior hi a u B.pos).center x = Serre.Excision.density (E := line A) gy
      (antiForm by' (KahlerOne.sections i bx by' u)) (trace hi a) x.val := by
  have hm := B.center_mem x
  let L := linear B.Q B.j (i.val.base x.val)
  let M := ContinuousLinearEquiv.refl ℝ (H (q+1))
  let α := wedge (B.Q.divided hi (i.val.base x.val) L a) (B.Q.ambientAnti (i.val.base x.val) L u)
  change wedge (B.Q.divided hi (B.D.f (x,0)) (linear B.Q B.j (B.D.f (x,0))) a)
    (B.Q.ambientAnti (B.D.f (x,0)) (linear B.Q B.j (B.D.f (x,0))) u) (B.D.h (x,0)) = _
  rw [B.center_eq]
  exact (B.horizontal_normalized x hm α).trans (patch_serre_density B.Q hm.2 L M gy a u)

namespace Panels
variable (P : Panels F gy)

/-- Selection of a panel has no effect on the central density. -/
theorem outerResidue_density :
    P.outerResidue a u = Serre.Excision.density (E := line A) gy
      (antiForm by' (KahlerOne.sections i bx by' u)) (trace hi a) := by
  funext y
  exact (P.panel (P.C.first y)).outer_center a u ⟨y,P.subset (P.C.first y) rfl⟩

open MeasureTheory
variable [T2Space Y] [my : MeasurableSpace Y] [BorelSpace Y]
  (hy : gy.Kahler) (θ : dualCycle by') (hθ : trace hi a = θ.val)

include hθ in
theorem outerResidue_integral :
    (∫ y, P.outerResidue a u y ∂HodgeVolume.dV gy) = Serre.integral (E := line A) gy
      (antiCycle gy hy (KahlerOne.sections i bx by' u)).val θ.val := by
  have hm : my = borel Y := BorelSpace.measurable_eq
  subst my
  rw [P.outerResidue_density,antiCycle_val,hθ]
  rfl

attribute [local instance] OrderedCech.has_ext AnalyticGeometry.Picard.Torus.complexOnO
include hθ hy in
theorem outerResidue_pairing (hx : gx.Kahler) :
    (∫ y, P.outerResidue a u y ∂HodgeVolume.dV gy) =
    pairing gy (Nat.add_comm 1 q) (CanonicalDual.project (iso A) by' q θ)
      (holLinear i (conjugate gx hx u)) := by
  have hv : antiClass by' (antiCycle gy hy (KahlerOne.sections i bx by' u)) =
      holLinear i (conjugate gx hx u) :=
    ((dol_eq _ by').trans (conjugate_class gy hy _).symm).trans
      (KahlerOne.compat_sections i gx hx gy hy u).symm
  rw [P.outerResidue_integral a u hy θ hθ,integral_pairing,hv]

variable [SecondCountableTopology Y]
include hθ in
theorem metric_outer_serre :
    Tendsto (fun s => ∫ p, P.outerDensity a u s p
      ∂LocalDisk.periodMeasure (HodgeVolume.dV gy)) (𝓝[>] (0:ℝ))
      (𝓝 (-(2 * (Real.pi : ℂ) * Complex.I) * Serre.integral (E := line A) gy
        (antiCycle gy hy (KahlerOne.sections i bx by' u)).val θ.val)) := by
  rw [← P.outerResidue_integral a u hy θ hθ]
  exact P.metric_outer a u

include hy in
/-- For the cochain map before the transverse sign correction, the boundary
factor is the exterior orientation factor times the sign in degree q. -/
theorem metric_outer_pairing (hx : gx.Kahler)
    (hr : (residueComplex hi bx by').res.onOpen q ⊤ a = θ.val) :
    Tendsto (fun s => ∫ p, P.outerDensity a u s p
      ∂LocalDisk.periodMeasure (HodgeVolume.dV gy)) (𝓝[>] (0:ℝ))
      (𝓝 ((SerreTube.factor * sign q) *
        pairing gy (Nat.add_comm 1 q) (CanonicalDual.project (iso A) by' q θ)
          (holLinear i (conjugate gx hx u)))) := by
  have he : trace hi a = (sign q • θ : dualCycle by').val := by
    rw [trace,hr]
    rfl
  have h := P.metric_outer a u
  rw [P.outerResidue_pairing a u hy _ he hx,map_smul,map_smul,LinearMap.smul_apply,
    smul_eq_mul,← mul_assoc] at h
  exact h

end Panels
end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.Panel.outer_center
#print axioms KT3.SerreRestriction.NormalCover.Panels.outerResidue_density
#print axioms KT3.SerreRestriction.NormalCover.Panels.outerResidue_integral
#print axioms KT3.SerreRestriction.NormalCover.Panels.outerResidue_pairing
#print axioms KT3.SerreRestriction.NormalCover.Panels.metric_outer_serre
#print axioms KT3.SerreRestriction.NormalCover.Panels.metric_outer_pairing