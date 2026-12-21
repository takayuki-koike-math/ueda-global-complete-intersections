import FlatExtensionProduct
import ProductExtensionAgreement
import NormalPicardUnit
import ProductNumerator

/-! # Compact tubes over the mixed overlaps of the base cover -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open UedaEstimate UedaEstimate.Cech
open KT3.IdealSequence ANNS.ChapterIII.ComplexTangent Set
open scoped Classical Topology

namespace KT3.SerreRestriction.StepTwo.ProductCover
open DivisorSystem
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {O : J → Opens Y}
    {n : ℕ} (P : ProductCover i O n)
    {j k : J} {p : Y}
    {V : J → Set Y} (E : P.Extension V) {R : ℝ}

/-- The exact product chart includes the entire ray up to the open radius. -/
theorem product_ray (hprod : P.HasProducts R) (hj : p ∈ O j)
    {w : ℂ} (hw : ‖w‖ < R) :
    P.ray j p w ∈ P.W j ∧ P.projectBase j (P.ray j p w) = p ∧ P.w j (P.ray j p w) = w := by
  have hm : (P.d j p,w) ∈ scalarBlocks n '' (P.c j '' (P.W j : Set X)) := by
    rw [hprod j]
    exact ⟨⟨p,hj,rfl⟩,mem_ball_zero_iff.mpr hw⟩
  obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := hm
  have h : P.ray j p w = x := by
    rw [ray,← he,ContinuousLinearEquiv.symm_apply_apply,(P.c j).left_inv (P.src j hx)]
  rw [h]
  have h₁ : (Slice.blocks n 1 (P.c j x)).1 = P.d j p := congrArg Prod.fst he
  exact ⟨hx,(congrArg (P.d j).symm h₁).trans ((P.d j).left_inv (P.sub j hj)),
    (P.last j _ hx).trans (congrArg Prod.snd he)⟩

namespace Extension
variable {P}

/-- Only the extended ratio is evaluated over boundary points. Its value
has unit norm by continuity along the genuine mixed overlap. -/
theorem ratio_center (hu : P.UnitFrames) (hp : p ∈ closure ((O j : Set Y) ∩ V k)) :
    ‖E.ratio j k (P.ray j p 0)‖ = 1 := by
  let S := (O j : Set Y) ∩ V k
  let := mem_closure_iff_nhdsWithin_neBot.mp hp
  have ht : Tendsto (fun y : Y => (y,(0 : ℂ))) (𝓝[S] p) (𝓝 (p,0)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  apply tendsto_nhds_unique_of_eventuallyEq
    ((E.changes.ratio_cont j k p hp).tendsto.comp ht).norm tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hk := E.inner k (subset_closure hy.2)
  change ‖E.changes.L j k y 0‖ = 1
  rw [(E.factor_eq j k y hy.1 hk).self_of_nhds,Function.comp_apply,P.ray_zero hy.1]
  exact hu j k y hy.1 hk

theorem mixed_tube [CompactSpace Y] [Finite J] (hu : P.UnitFrames) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ j k, ∀ p ∈ closure ((O j : Set Y) ∩ V k),
      P.ray j p w ∈ E.larger j ⊓ P.W k ∧ 1 / 2 < ‖E.ratio j k (P.ray j p w)‖ := by
  apply eventually_all.mpr
  intro j
  apply eventually_all.mpr
  intro k
  apply Leading.compact_tube isClosed_closure.isCompact
    (fun p w => P.ray j p w ∈ E.larger j ⊓ P.W k ∧ 1 / 2 < ‖E.ratio j k (P.ray j p w)‖)
  intro p hp
  have hj := closure_mono inter_subset_left hp
  have hk := E.inner k (closure_mono inter_subset_right hp)
  have hx : P.ray j p 0 ∈ E.larger j ⊓ P.W k := by
    rw [E.center_ray hj]
    exact ⟨E.contains _ _ hj,(P.trace k p).mpr hk⟩
  have hr : 1 / 2 < ‖E.ratio j k (P.ray j p 0)‖ := by
    rw [E.ratio_center hu hp]
    norm_num
  exact ((E.family_cont hj).eventually ((E.larger j ⊓ P.W k).isOpen.eventually_mem hx)).and
    ((E.changes.ratio_cont j k p hp).norm.eventually (lt_mem_nhds hr))

end Extension
end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.product_ray
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.Extension.ratio_center
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.Extension.mixed_tube
