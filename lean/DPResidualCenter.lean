import DPResidualOff

/-! # The zero set of the divided tuple is exactly the strict transform -/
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

open Blow

theorem center_division (bx : AX.Pure (n+m)) (tr : IsTransverse i bx s)
    (hz : NoOtherZeros i s) (hp : c.proj z = i.val.base q) :
    DividesAt c s z := by
  obtain ⟨U,a,ha,_,_⟩ := tr q
  obtain ⟨B,hb,hs,he⟩ := center_matrix c bx tr a ha
  obtain ⟨k,hk⟩ := raw_cover c z (hp.symm ▸ c.mem)
  let f := Radial.pivot k
  have hpatch : z ∈ (patch c f).source := hk
  let g := residual c f B
  have hg : c.atlas.Good g z := good_residual c f B hpatch hp hb
  have eq (x : c.space) (h : x ∈ (patch c f).source) :
      components s a (c.proj x) = exceptionalEq c f x • g x := by
    rw [← he _ (c.in_inner.mp h.1)]
    exact (congrArg (B (c.e (c.proj x))) (radial c f h)).trans (map_smul _ _ _)
  refine ⟨U,a,some k,hp.symm ▸ ha,hk,g,hg,?_,?_,fun h0 _ => residual_onto c f B hpatch hp hb hs h0⟩
  · filter_upwards [(patch c f).open_source.eventually_mem hpatch] with y hy
    rw [Radial.coord_eq]
    exact eq y hy
  have ev : ∀ᶠ y in 𝓝 z, c.proj y ≠ i.val.base q →
      (c.proj y ∈ baseLocus i ↔ g y = 0) := by
    filter_upwards [(patch c f).open_source.eventually_mem hpatch,
      (c.regular z).1.eventually (U.isOpen.eventually_mem (hp.symm ▸ ha))] with y hy hu
    intro hn
    have ht := mt (exceptional_iff c f hy).mp hn
    rw [base_iff bx tr hz a hu,eq y hy,smul_eq_zero,or_iff_right ht]
  rw [transform,mem_closure_iff_frequently]
  constructor
  · intro h
    by_contra hn
    obtain ⟨y,⟨hy,hi⟩,hey,hny⟩ := (h.and_eventually
      (ev.and (hg.continuousAt.eventually_ne hn))).exists
    exact hny ((hey hy).mp hi)
  intro h0
  exact ((residual_limit c f B hpatch hp hb hs h0).and_eventually ev).mono
    fun _ hy => ⟨hy.1.1, (hy.2 hy.1.1).mpr hy.1.2⟩

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.center_division
