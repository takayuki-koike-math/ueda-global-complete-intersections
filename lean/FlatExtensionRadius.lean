import FlatExtensionNarrow

/-! # A common chart radius inside any open neighborhood of the hypersurface -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open KT3.IdealSequence KT3.Primitive KT3.ResidueStalks
open scoped Classical Topology
namespace KT3.SerreRestriction.StepTwo.ProductCover
open DivisorSystem
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 1200000

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {O : J → Opens Y}
    {n : ℕ} (P : ProductCover i O n) {r R : ℝ} (hr : 0 < r)

theorem narrow_products (h : P.HasProducts R) (hle : r ≤ R) :
    (P.narrow hr).HasProducts r := by
  intro j
  change scalarBlocks n '' (P.c j '' (P.thinner r j : Set X)) =
    (P.d j '' (O j : Set Y)) ×ˢ Metric.ball (0 : ℂ) r
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨P.projects j x hx.1,?_⟩
    rw [Metric.mem_ball,dist_zero_right]
    exact hx.2
  · intro hz
    have hz' : z ∈ scalarBlocks n '' (P.c j '' (P.W j : Set X)) := by
      rw [h j]
      exact ⟨hz.1,Metric.ball_subset_ball hle hz.2⟩
    obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := hz'
    have hd := hz.2
    rw [Metric.mem_ball,dist_zero_right] at hd
    exact ⟨_,⟨x,⟨hx,hd⟩,rfl⟩,rfl⟩

theorem recover_ray (j : J) {x : X} (hx : x ∈ P.W j) :
    P.ray j (P.projectBase j x) (normalCoord n (P.c j x)) = x := by
  rw [ray,(P.project hx).2]
  change (P.c j).symm ((scalarBlocks n).symm (scalarBlocks n (P.c j x))) = x
  rw [ContinuousLinearEquiv.symm_apply_apply,(P.c j).left_inv (P.src j hx)]

variable [CompactSpace Y] [Finite J] {V : J → Set Y} (E : P.Extension V)

include E in
theorem common_radius (W : Opens X) (hw : ∀ y, i.val.base y ∈ W) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {r : ℝ}, r ≤ ε → iSup (P.thinner r) ≤ W := by
  have he : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ j, ∀ p ∈ closure (O j : Set Y), P.ray j p w ∈ W := by
    apply eventually_all.mpr
    intro j
    apply Leading.compact_tube isClosed_closure.isCompact (fun p w => P.ray j p w ∈ W)
    intro p hp
    exact (E.family_cont hp).tendsto.eventually (W.isOpen.eventually_mem
      (show P.ray j p 0 ∈ W from (E.center_ray hp).symm ▸ hw p))
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨ε,hε,fun {r} hle x hx => ?_⟩
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hx
  have ht : normalCoord n (P.c j x) ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball,dist_zero_right]
    exact lt_of_lt_of_le hj.2 hle
  have hm := hs ht j (P.projectBase j x) (subset_closure (P.project hj.1).1)
  rwa [P.recover_ray j hj.1] at hm

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.narrow_products
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.recover_ray
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.common_radius
