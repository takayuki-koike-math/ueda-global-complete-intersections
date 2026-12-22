import DPGlobalSections

/-! # Strict transforms of subfamilies in arbitrary blow-up charts -/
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

theorem projected_limit {l : ℕ} (P : H m →L[ℂ] H l) (hs : Function.Surjective P)
    (bx : AX.Pure (n+m)) (tr : IsTransverse i bx s)
    {t : Fin m → Descent.Frame.sec (corrected c F).sheaf ⊤} (ht : Factorizes c F s t)
    (hp : c.proj z = i.val.base q)
    (h0 : ∀ (W : Opens c.space) (b : Descent.Frame (corrected c F).sheaf W), z ∈ W →
      P (components t b z) = 0) :
    ∃ᶠ y in 𝓝 z, c.proj y ≠ i.val.base q ∧
      ∀ (U : Opens X) (a : Descent.Frame F.sheaf U), c.proj y ∈ U →
        P (components s a (c.proj y)) = 0 := by
  obtain ⟨U,a,ha,_,_⟩ := tr q
  obtain ⟨B,hb,hs',he⟩ := center_matrix c bx tr a ha
  obtain ⟨k,hk⟩ := raw_cover c z (hp.symm ▸ c.mem)
  let f := Radial.pivot k
  have hpatch : z ∈ (patch c f).source := hk
  let g := residual c f B
  have eq (x : c.space) (h : x ∈ (patch c f).source) :
      components s a (c.proj x) = exceptionalEq c f x • g x := by
    rw [← he _ (c.in_inner.mp h.1)]
    exact (congrArg (B (c.e (c.proj x))) (radial c f h)).trans (map_smul _ _ _)
  have hu : c.proj z ∈ U := hp.symm ▸ ha
  have hg := factor_germ c ht a (some k) hu hk g (good_residual c f B hpatch hp hb) (by
    filter_upwards [(patch c f).open_source.eventually_mem hpatch] with y hy
    rw [Radial.coord_eq]
    exact eq y hy)
  let D := fun u => P.comp (B u)
  have hd : AnalyticAt ℂ D 0 :=
    ((ContinuousLinearMap.compL ℂ (H (r+1)) (H m) (H l) P).analyticAt _).comp hb
  have hz : P (g z) = 0 := by
    rw [← hg.eq_of_nhds]
    exact h0 (domain c U (some k)) _ ⟨hu,hk⟩
  apply ((residual_limit c f D hpatch hp hd (hs.comp hs') hz).and_eventually
    (((patch c f).open_source.eventually_mem hpatch).and
      ((c.regular z).1.eventually (U.isOpen.eventually_mem hu)))).mono
  rintro y ⟨⟨hn,hy⟩,hw,hu'⟩
  refine ⟨hn,fun V b hv => ?_⟩
  change P (g y) = 0 at hy
  rw [components_change s b a hv hu',eq y hw,map_smul,map_smul,hy,smul_zero,smul_zero]

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.projected_limit
