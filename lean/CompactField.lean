import OrientedField
import SmallSpherePatches
import CompactDiscs

/-! # A common disk on each compact piece and tangency along the zero section -/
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

open Set

omit [TopologicalSpace Z] in
theorem zero (x : Z) : F.pointAt k c (x,0) = i.val.base (c x) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  exact (F.V k).exponentialMap_zero _

theorem common_disk [CompactSpace Z] (hc : Continuous c) (hk : ∀ x, c x ∈ F.S k)
    (hm : ∀ x, i.val.base (c x) ∈ domain Q j) :
    ∃ R : ℝ, 0 < R ∧ R ≤ F.r ∧
      MapsTo (F.pointAt k c) (cylinder Z R) (domain Q j) ∧
      ∀ p ∈ cylinder Z R, Q.gradient (F.pointAt k c p) Q.w ≠ 0 := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let := by'.real ∞
  let P := fun x z => F.pointAt k c (x,z) ∈ domain Q j ∧
    Q.gradient (F.pointAt k c (x,z)) Q.w ≠ 0
  have H : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ x ∈ (univ : Set Z), P x z := by
    apply Leading.compact_tube isCompact_univ
    intro x _
    have ht : ContinuousAt (F.pointAt k c) (x,0) :=
      ((F.oriented k).smooth (c x) (hk x) 0 (norm_zero.trans_lt F.pos)).continuousAt.comp
        (f := fun p : Z × ℂ => (c p.1,p.2))
        ((hc.comp continuous_fst).prodMk continuous_snd).continuousAt
    rw [ContinuousAt,F.zero k c x] at ht
    filter_upwards [ht (((centers bx).chart j).open_source.mem_nhds (hm x).1),
      ht (Q.transverse_near (hm x).2)] with p hp hg
    exact ⟨⟨hp,hg.1⟩,hg.2⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp H
  have A (p : Z × ℂ) (hp : p ∈ cylinder Z (min r F.r)) : P p.1 p.2 :=
    hs (mem_ball_zero_iff.mpr (lt_min_iff.mp (mem_ball_zero_iff.mp hp.2)).1) p.1 trivial
  exact ⟨min r F.r,lt_min hr F.pos,min_le_right _ _,fun p hp => (A p hp).1,
    fun p hp => (A p hp).2⟩

omit [T2Space X] [CompactSpace Y] [ConnectedSpace Y] in
theorem tangent_of_curve {g : ℝ → X} {L : ℝ →L[ℝ] H (q+1+1)}
    (hm : g 0 ∈ domain Q j) (hc : ContinuousAt g 0)
    (hg : ∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ range i.val.base)
    (hd : letI := bx.charted
          HasFDerivAt ((centers bx).chart j ∘ g) L 0) :
    Q.gradient (g 0) (linear Q j (g 0) (L 1)) = 0 := by
  have hw := hasFDerivAt_along Q j hm hc hd
  have he : (fun _ : ℝ => (0 : ℂ)) =ᶠ[𝓝 0] Atlas.extend (eqn Q.a) ∘ g := by
    filter_upwards [hg,hc.eventually (Q.U.isOpen.eventually_mem hm.2)] with t ht hu
    obtain ⟨y,hy⟩ := ht
    rw [Function.comp_apply,← hy]
    exact (equation_zero Q (hy.symm ▸ hu)).symm
  have hl := (hw.congr_of_eventuallyEq he).unique (hasFDerivAt_const (0:ℂ) (0:ℝ))
  rw [← Q.differential_apply]
  exact DFunLike.congr_fun hl 1

/-- Fix a compact piece in one normal panel. The input vectors are actual
velocities of curves on the divisor at zero. The construction supplies the
common radius, vertical derivative, transversality and all disk equations. -/
theorem realize [CompactSpace Z] (hc : Continuous c) (hk : ∀ x, c x ∈ F.S k)
    (hm : ∀ x, i.val.base (c x) ∈ domain Q j)
    (h : Z × ℂ → Fin (2*(q+1)) → H (q+1+1))
    (hr : 0 < R) (ch : ContinuousOn h (cylinder Z R))
    (hn : ∀ x, F.slope k Q j c x 1 ≠ 0)
    (hI : ∀ x, F.slope k Q j c x Complex.I = F.slope k Q j c x 1 * Complex.I)
    (hy : ∀ x b, ∃ (g : ℝ → X) (L : ℝ →L[ℝ] H (q+1+1)),
      g 0 = i.val.base (c x) ∧ ContinuousAt g 0 ∧ (∀ᶠ t in 𝓝 (0 : ℝ), g t ∈ range i.val.base) ∧
      (letI := bx.charted
       HasFDerivAt ((centers bx).chart j ∘ g) L 0) ∧ L 1 = h (x,0) b) :
    ∃ r : ℝ, 0 < r ∧ r ≤ F.r ∧ r ≤ R ∧ ∃ D : MovingChart.Field Q j Z r,
      D.f = F.pointAt k c ∧ D.vertical = F.vertical k j c ∧ D.h = h := by
  obtain ⟨s,hs,hs',hd,ht⟩ := F.common_disk k Q j c hc hk hm
  let r := min s R
  have H : cylinder Z r ⊆ cylinder Z s :=
    Set.prod_mono Set.Subset.rfl (Metric.ball_subset_ball (min_le_left _ _))
  have H' : cylinder Z r ⊆ cylinder Z R :=
    Set.prod_mono Set.Subset.rfl (Metric.ball_subset_ball (min_le_right _ _))
  have hy' (x : Z) (b : Fin (2*(q+1))) :
      Q.gradient (F.pointAt k c (x,0))
        (linear Q j (F.pointAt k c (x,0)) (h (x,0) b)) = 0 := by
    obtain ⟨g,L,hg,hc',ht',hd',hb⟩ := hy x b
    rw [F.zero,← hg,← hb]
    exact tangent_of_curve Q j (g := g) (L := L) (by rw [hg]; exact hm x) hc' ht' hd'
  have hl : r ≤ F.r := (min_le_left s R).trans hs'
  exact ⟨r,lt_min hs hr,hl,min_le_right _ _,
    F.field k Q j c hl hc hk (fun _ hp => hd (H hp)) (fun p hp => ht p (H hp))
      h (ch.mono H') hn hI hy',rfl,rfl,rfl⟩

end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.NormalCover.common_disk
#print axioms KT3.SerreRestriction.NormalCover.tangent_of_curve
#print axioms KT3.SerreRestriction.NormalCover.realize
