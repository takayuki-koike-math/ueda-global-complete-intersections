import OrientedSlope
import AdjunctionVolumeChart

/-! # The kernel of a local ideal generator and the nonzero vertical slope -/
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

open AnalyticGeometry.Adjunction
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.Volume
open Function


section Gradient
variable (Q : ResidueStalks.Patch i bx by') (y : Y) (hy : i.val.base y ∈ Q.U)

include hi hy in
omit [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y] in
theorem grad_zero_iff_image (v : H (q+1+1)) :
    grad bx (i.val.base y) (Atlas.extend (eqn Q.a)) (i.val.base y) v = 0 ↔
      ∃ u : H (q+1), mapD bx by' i.val.base y (i.val.base y) y u = v := by
  let L := grad bx (i.val.base y) (Atlas.extend (eqn Q.a)) (i.val.base y)
  let D := mapD bx by' i.val.base y (i.val.base y) y
  have hn := grad_ne hi bx by' y hy Q.a
  have hw : ∃ w, L w ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  obtain ⟨w,hw⟩ := hw
  have h := ResidueStalks.immersion hi
  have ht : Injective D := mapD_injective bx by' i.val.base h (by'.mem y) (bx.mem _)
  have ha : ∀ u, L (D u) = 0 := annihilate bx by' h.regular (by'.mem y) (bx.mem _)
    (Atlas.extend_good (eqn Q.a) hy) (zero_eventually y hy Q.a)
  constructor
  · intro hz
    obtain ⟨a,he⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (Volume.basis ha hw ht) v
    have hr := Volume.normal (w := w) ha a
    rw [he] at hr
    have hz' : a 0 = 0 := (mul_eq_zero.mp (hr.symm.trans hz)).resolve_right hw
    rw [Volume.eval,hz',zero_smul,zero_add] at he
    exact ⟨_,he⟩
  · rintro ⟨u,rfl⟩
    exact ha u

include hi hy in
omit [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y] in
theorem grad_zero_iff_tangent (v : H (q+1+1)) :
    letI := by'.charted
    letI := bx.charted
    grad bx (i.val.base y) (Atlas.extend (eqn Q.a)) (i.val.base y) v = 0 ↔
      v ∈ tangentImage (Y := Y) (M := X) (H (q+1)) (H (q+1+1)) i.val.base y := by
  let := by'.charted
  let := bx.charted
  have h := ResidueStalks.immersion hi
  let f : Y → X := i.val.base
  let D := mfderiv 𝓘(ℝ,H (q+1)) 𝓘(ℝ,H (q+1+1)) f y
  have hd (u : H (q+1)) : D u = mapD bx by' f y (f y) y u := by
    have he := by'.mfderiv_real bx h.regular y u
    rw [← mapD_at] at he
    exact he
  rw [grad_zero_iff_image hi Q y hy]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u,hd u⟩
  · rintro ⟨u,hu⟩
    exact ⟨u,(hd u).symm.trans hu⟩

end Gradient

namespace NormalCover
variable {hi gx} (F : NormalCover hi gx by') (k : Fin F.count)
    (Q : ResidueStalks.Patch i bx by') (j : letI := bx.charted; (centers bx).Index)
    {Z : Type} (c : Z → Y)

theorem slope_ne_of_ne (x : Z) (hk : c x ∈ F.S k)
    (hm : i.val.base (c x) ∈ domain Q j) {v : ℂ} (hv : v ≠ 0) :
    F.slope k Q j c x v ≠ 0 := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  rw [F.slope_grad k Q j c x hk hm v]
  intro hz
  have hmem := (grad_zero_iff_tangent hi Q (c x) hm.2 _).mp hz
  obtain ⟨u,hu⟩ := hmem
  have he := (mem_perpendicular (Y := Y) (M := X) (F := H (q+1)) (i := i.val.base)
    gx.nativeMetric (c x) _).mp (F.velocity_mem k (c x) hk v) u
  have h : gx.nativeMetric.inner (i.val.base (c x)) (F.normalVelocity k (c x) v)
      (F.normalVelocity k (c x) v) = 0 :=
    (congrArg (gx.nativeMetric.inner (i.val.base (c x))
      (F.normalVelocity k (c x) v)) hu.symm).trans he
  exact (gx.nativeMetric.pos _ _ (F.velocity_ne k (c x) hk hv)).ne' h

theorem slope_ne (x : Z) (hk : c x ∈ F.S k) (hm : i.val.base (c x) ∈ domain Q j) :
    F.slope k Q j c x 1 ≠ 0 :=
  F.slope_ne_of_ne k Q j c x hk hm one_ne_zero

end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.grad_zero_iff_image
#print axioms KT3.SerreRestriction.grad_zero_iff_tangent
#print axioms KT3.SerreRestriction.NormalCover.slope_ne_of_ne
#print axioms KT3.SerreRestriction.NormalCover.slope_ne
