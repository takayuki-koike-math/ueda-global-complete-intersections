import DPResidualCenter
import DPDivideExact

/-! # Global sections of the corrected line cut out the strict transform transversely -/
open TopologicalSpace Filter Set CategoryTheory
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7800
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Strict
noncomputable section
variable {r m n : ℕ}

open HolBundle
variable {X Y : TopCat.{0}} [T1Space X] {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {q : Y} {F : HolBundle.Object AX 1}
    {s : Fin m → Descent.Frame.sec F.sheaf ⊤} (c : Center AX (i.val.base q) r)
    {z : c.space}

open Blow Blow.Divide

theorem factor_germ {t : Fin m → Descent.Frame.sec (corrected c F).sheaf ⊤}
    (ht : Factorizes c F s t) {U : Opens X} (a : Descent.Frame F.sheaf U)
    (j : Radial.Idx r) (ha : c.proj z ∈ U) (hj : z ∈ Radial.U c j)
    (g : c.space → H m) (hg : c.atlas.Good g z)
    (he : ∀ᶠ y in 𝓝 z, components s a (c.proj y) = Radial.equation c j y • g y) :
    components t (Divide.basis c F a j) =ᶠ[𝓝 z] g := by
  let W := domain c U j
  let b := Divide.basis c F a j
  have hz : z ∈ W := ⟨ha,hj⟩
  filter_upwards [W.isOpen.eventually_mem hz,hg.near,he.eventually_nhds] with x hx h h'
  have : (𝓝[c.divisorᶜ] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (c.dense x)
  refine tendsto_nhds_unique_of_eventuallyEq
    ((components_good t b hx).continuousAt.tendsto.mono_left
      (show 𝓝[c.divisorᶜ] x ≤ 𝓝 x from nhdsWithin_le_nhds))
    (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (W.isOpen.mem_nhds hx),
    mem_nhdsWithin_of_mem_nhds h'] with y hy hw hh
  have ne := ne_of_eq_of_ne (Radial.eq_off c j hy).symm (Radial.nonzero c j hw.2)
  exact smul_right_injective _ ne ((ht U a j y hw.1 hw.2).symm.trans hh)

theorem divided_tuple (bx : AX.Pure (n+m)) (tr : IsTransverse i bx s)
    (hz : NoOtherZeros i s) (hc : IsClosed (baseLocus i)) :
    ∃ t : Fin m → Descent.Frame.sec (corrected c F).sheaf ⊤,
      Factorizes c F s t ∧ ∀ z : c.space, ∃ W : Opens c.space,
        ∃ b : Descent.Frame (corrected c F).sheaf W, z ∈ W ∧ ResultAt c (components t b) z := by
  have hd (x : c.space) : DividesAt c s x := by
    by_cases h : c.proj x = i.val.base q
    · exact center_division c bx tr hz h
    exact outside_division c bx tr hz hc h
  obtain ⟨t,ht,_⟩ := divide_exact c F s (fun x => by
    obtain ⟨U,a,j,hu,hj,g,hg,e,_⟩ := hd x
    exact ⟨U,a,j,hu,hj,g,hg,e⟩)
  refine ⟨t,ht,fun x => ?_⟩
  obtain ⟨U,a,j,hu,hj,g,hg,e,hzero,hr⟩ := hd x
  have he := factor_germ c ht a j hu hj g hg e
  refine ⟨domain c U j,Divide.basis c F a j,⟨hu,hj⟩,by rw [he.eq_of_nhds]; exact hzero,?_⟩
  intro h0 l d hd' hx
  rw [(he.comp_tendsto (d.tendsto_symm hx)).fderiv_eq]
  exact hr (he.eq_of_nhds.symm.trans h0) l d hd' hx

/-- For any presentation of the blow-up and any parametrization of the
strict transform. This covers each divisor in the flag and also the full tuple. -/
theorem global_sections (bx : AX.Pure (n+m)) (tr : IsTransverse i bx s)
    (hz : NoOtherZeros i s) (hi : ClosedEmbedding.Presentation i)
    {Z : TopCat.{0}} {D : Atlas Z} (j : D.object ⟶ c.atlas.object)
    (hj : Set.range (show Z → c.space from j.val.base) = transform c (baseLocus i))
    (b : c.atlas.Pure (n+m)) :
    ∃! t : Fin m → Descent.Frame.sec (corrected c F).sheaf ⊤,
      Factorizes c F s t ∧ IsTransverse j b t ∧ NoOtherZeros j t := by
  obtain ⟨t,ht,hg⟩ := divided_tuple c bx tr hz hi.closed.isClosed_range
  refine ⟨t,⟨ht,?_,?_⟩,fun u hu => factorizes_unique c F s hu.1 ht⟩
  · intro p
    obtain ⟨W,a,hw,h0,hr⟩ := hg (j.val.base p)
    have e := h0.mp (hj ▸ (show j.val.base p ∈ Set.range (show Z → c.space from j.val.base)
      from ⟨p,rfl⟩))
    exact ⟨W,a,hw,e,hr e _ _ (b.admitted _) (b.mem _)⟩
  intro x U a hx hx'
  obtain ⟨W,d,hw,h0,_⟩ := hg x
  rw [← hj] at h0
  exact h0.mpr (by rw [components_change t d a hw hx,hx',smul_zero])

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.factor_germ
#print axioms KT3.CI.DP.Strict.divided_tuple
#print axioms KT3.CI.DP.Strict.global_sections
