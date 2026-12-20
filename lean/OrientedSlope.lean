import CompactField
import NormalFiberIsometry

/-! # Identifying the principal slope with the derivative in the normal direction -/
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


open AnalyticGeometry.Adjunction

def normalVelocity (y : Y) : ℂ →L[ℝ] H (q+1+1) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  exact (F.V k).velocity y

theorem velocity_mem (y : Y) (hk : y ∈ F.S k) (v : ℂ) :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    F.normalVelocity k y v ∈ perpendicular (Y := Y) (M := X) gx.nativeMetric (H (q+1)) (i.val.base : Y → X) y := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  exact (F.V k).velocity_mem y ((F.oriented k).regular y hk 0)
    ((F.oriented k).smooth y hk 0 (norm_zero.trans_lt F.pos)) v

theorem velocity_norm (y : Y) (hk : y ∈ F.S k) (v : ℂ) :
    letI := bx.charted
    letI := bx.real ∞
    Real.sqrt (gx.nativeMetric.inner (i.val.base y) (F.normalVelocity k y v)
      (F.normalVelocity k y v)) = ‖v‖ := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  exact (F.V k).velocity_norm y ((F.oriented k).regular y hk 0)
    ((F.oriented k).smooth y hk 0 (norm_zero.trans_lt F.pos)) v

theorem velocity_ne (y : Y) (hk : y ∈ F.S k) {v : ℂ} (hv : v ≠ 0) :
    F.normalVelocity k y v ≠ 0 := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  exact (F.V k).velocity_ne y ((F.oriented k).regular y hk 0)
    ((F.oriented k).smooth y hk 0 (norm_zero.trans_lt F.pos)) hv

omit [TopologicalSpace Z] in
/-- Compute the same derivative in the integration chart and in the
preferred holomorphic chart centered at the base point. -/
theorem slope_grad (x : Z) (hk : c x ∈ F.S k)
    (hm : i.val.base (c x) ∈ domain Q j) (v : ℂ) :
    F.slope k Q j c x v =
      grad bx (i.val.base (c x)) (Atlas.extend (eqn Q.a)) (i.val.base (c x))
        (F.normalVelocity k (c x) v) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let p := i.val.base (c x)
  let γ (z : ℂ) := F.pointAt k c (x,z)
  let f := Atlas.extend (eqn Q.a)
  let d := bx.coord p
  have hz : γ 0 = p := F.zero k c x
  have hs := (F.oriented k).smooth (c x) hk 0 (norm_zero.trans_lt F.pos)
  have hc : ContinuousAt γ 0 :=
    hs.continuousAt.comp (f := fun z => (c x,z)) (continuousAt_const.prodMk_nhds continuousAt_id)
  have hd : HasFDerivAt (d ∘ γ) (F.normalVelocity k (c x)) 0 :=
    (F.V k).velocity_hasFDerivAt (c x) ((F.oriented k).regular _ hk _) hs
  have hf : HasFDerivAt (f ∘ d.symm) ((grad bx p f p).restrictScalars ℝ) ((d ∘ γ) 0) := by
    rw [Function.comp_apply,hz]
    exact (((Atlas.good_iff (bx.admitted p) (bx.mem p)).mp (Atlas.extend_good (eqn Q.a) hm.2)).differentiableAt.hasFDerivAt).restrictScalars ℝ
  have h₂ : HasFDerivAt (f ∘ γ)
      (((grad bx p f p).restrictScalars ℝ).comp (F.normalVelocity k (c x))) 0 := by
    apply (hf.comp 0 hd).congr_of_eventuallyEq
    have he : γ 0 ∈ d.source := Set.mem_of_eq_of_mem hz (bx.mem p)
    filter_upwards [hc.eventually (d.open_source.eventually_mem he)] with z h
    exact congrArg f (d.left_inv h).symm
  have h₁ := hasFDerivAt_along Q j (Set.mem_of_eq_of_mem hz hm) hc
    ((F.V k).field_hasFDerivAt _ ((centers bx).modelCover.chart_smooth j) (c x) 0 hs
      (Set.mem_of_eq_of_mem hz hm.1))
  have he := DFunLike.congr_fun (h₁.unique h₂) v
  exact (Q.differential_apply (linear Q j (γ 0)) (F.vertical k j c (x,0) v)).symm.trans he

omit [TopologicalSpace Z] in
theorem slope_velocity (x : Z) (hk : c x ∈ F.S k)
    (hm : i.val.base (c x) ∈ domain Q j) (v : ℂ) :
    F.slope k Q j c x v =
      Q.gradient (i.val.base (c x))
        (bx.velocity (i.val.base (c x)) Q.q (i.val.base (c x)) (F.normalVelocity k (c x) v)) :=
  (F.slope_grad k Q j c x hk hm v).trans
    (grad_change bx (Atlas.extend_good (eqn Q.a) hm.2) (bx.mem _) (Q.sourceX hm.2) _)

omit [TopologicalSpace Z] in
theorem slope_real_velocity (x : Z) (hk : c x ∈ F.S k)
    (hm : i.val.base (c x) ∈ domain Q j) (v : ℂ) :
    let p := i.val.base (c x)
    F.slope k Q j c x v = Q.gradient p
      (fderiv ℝ (bx.coord Q.q ∘ (bx.coord p).symm) (bx.coord p p) (F.normalVelocity k (c x) v)) := by
  let p := i.val.base (c x)
  have ht : DifferentiableAt ℂ (bx.coord Q.q ∘ (bx.coord p).symm) (bx.coord p p) :=
    (bx.analytic (p := p) (q := Q.q) (z := p) ⟨bx.mem p,Q.sourceX hm.2⟩).differentiableAt
  exact (F.slope_velocity k Q j c x hk hm v).trans
    (congrArg (Q.gradient p) (DFunLike.congr_fun (ht.hasFDerivAt.restrictScalars ℝ).fderiv.symm _))

end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.velocity_mem
#print axioms KT3.SerreRestriction.NormalCover.velocity_norm
#print axioms KT3.SerreRestriction.NormalCover.velocity_ne
#print axioms KT3.SerreRestriction.NormalCover.slope_grad
#print axioms KT3.SerreRestriction.NormalCover.slope_velocity
#print axioms KT3.SerreRestriction.NormalCover.slope_real_velocity
