import MetricSpherePatch
import DiskNeighborhoods
import DiskFootprint

/-! # Simultaneous residue patches at the center and all small positive radii -/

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

variable {X Y : TopCat.{0}} [SecondCountableTopology X]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open LaurentFamily
variable (gy : Fundamental.Metric by') (u : HolOne bx) (a : PoleForm hi bx by')
    {P : Normal.Patch Y (q+1)} {t : ℝ}
    (U : Y → Set Y) (hU : ∀ y, U y ∈ 𝓝 y) (hp : 0 < t) (hr : t < bound hi gx by')


open ANNS.ChartTangentMaps

open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

open ANNS.ChapterIII AnalyticGeometry.Adjunction ANNS.FiberRotation

omit [SecondCountableTopology X] [CompactSpace X] [T2Space X]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
theorem _root_.KT3.ResidueStalks.Patch.transverse_near
    (Q : ResidueStalks.Patch i bx by') {y : Y} (hy : i.val.base y ∈ Q.U) :
    {x | x ∈ Q.U ∧ Q.gradient x Q.w ≠ 0} ∈ 𝓝 (i.val.base y) := by
  have hg := (grad_good bx (Atlas.extend_good (eqn Q.a) hy)
    (show i.val.base y ∈ (bx.coord Q.q).source from Q.sourceX hy)).clm_apply
      (Atlas.good_const Q.w)
  exact inter_mem (Q.U.isOpen.mem_nhds hy)
    (hg.continuousAt.eventually_ne (Q.transverse y hy))

include hi in
/-- The frame choice is fixed before the radius and works for all angular
frames, including discontinuous ones. It selects only finitely many patches. -/
theorem select_sphere_patches (by' : A.Pure (q+1)) :
    ∃ (Q : Y → ResidueStalks.Patch i bx by') (W : Y → Set Y) (D : FrameChoice W),
      (∀ y, i.val.base y ∈ (Q (D.index y)).U) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ (V : Angle (i := i) gx by') y l,
        let x := sphere gx by' V r (y,l)
        x ∈ (Q (D.index y)).U ∧ (Q (D.index y)).gradient x (Q (D.index y)).w ≠ 0 := by
  choose Q hQ using fun y : Y => ResidueStalks.Patch.exists_at hi bx by' (i.val.base y)
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let T := metricTube hi gx by'
  obtain ⟨W,D,hm,hs⟩ := T.patch_selection
    (fun y => {x | x ∈ (Q y).U ∧ (Q y).gradient x (Q y).w ≠ 0})
    (fun y => (Q y).transverse_near (hQ y))
  refine ⟨Q,W,D,fun y => (hm y).1,?_⟩
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds T.pos)] with r h hp hr
  intro V y l
  exact h y _ (V.projection_circle T hp hr (y,l)) (V.radius T (le_of_lt hp) (le_of_lt hr) (y,l))

theorem small_sphere_patches :
    ∃ Q : Y → ResidueStalks.Patch i bx by', (∀ y, i.val.base y ∈ (Q y).U) ∧
      ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ (hp : 0 < r) (hr : r < bound hi gx by')
        {P : Normal.Patch Y (q+1)} (R : MetricRead hi gx gy U hU hp hr P),
        ∃ B : SpherePatch R, B.Q = Q := by
  obtain ⟨Q,W,D,hm,hs⟩ := select_sphere_patches hi gx by'
  refine ⟨fun y => Q (D.index y),hm,?_⟩
  filter_upwards [hs] with r h
  intro hp hr P R
  exact ⟨⟨fun y => Q (D.index y),fun y l => (h R.V y l).1,fun y l => (h R.V y l).2⟩,rfl⟩

end
end KT3.SerreRestriction
#print axioms KT3.ResidueStalks.Patch.transverse_near
#print axioms KT3.SerreRestriction.select_sphere_patches
#print axioms KT3.SerreRestriction.small_sphere_patches
