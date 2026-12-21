import SliceZero
import IdealFrameGradient

/-! # A transverse defining section differs from an ideal generator by a unit -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Classical Topology
noncomputable section
namespace KT3.CI
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

open Descent Descent.Frame
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {n : ℕ} {i : A.object ⟶ AX.object} {M : Modules.Mod AX.object.space.toRingedSpace}

theorem simple_unit {s : Fin 1 → Frame.sec M ⊤} {bx : AX.Pure (n+1)}
    (h : IsTransverse i bx s) (hz : NoOtherZeros i s) {U : Opens X} {x : X}
    (hx : x ∈ U) (a : Frame M U) (b : Frame (KT3.IdealSequence.sheaf i) U) (t : AX.Ring U)
    (he : ∀ y : U, components s a y.val 0 = AX.object.value y t *
      Atlas.extend (KT3.IdealSequence.eqn b) y.val) :
    AX.object.value (U := U) ⟨x,hx⟩ t ≠ 0 := by
  intro ht
  have hz' : components s a x = 0 := by
    funext j
    rw [Subsingleton.elim j 0]
    exact (he ⟨x,hx⟩).trans (by rw [ht,zero_mul]; rfl)
  obtain ⟨p,rfl⟩ := hz x U a hx hz'
  let x := i.val.base p
  let c := bx.coord x
  have hx' : x ∈ c.source := bx.mem x
  let f := Atlas.extend t ∘ c.symm
  let g : H (n+1) → H 1 := fun z _ => Atlas.extend (IdealSequence.eqn b) (c.symm z)
  have hf : AnalyticAt ℂ f (c x) :=
    (Atlas.good_iff (bx.admitted x) hx').mp (Atlas.extend_good t hx)
  have hg : AnalyticAt ℂ g (c x) := by
    apply (analyticAt_pi_iff (f := fun j z => g z j)).mpr
    exact fun _ => (Atlas.good_iff (bx.admitted x) hx').mp
      (Atlas.extend_good (IdealSequence.eqn b) hx)
  have hval (y : U) : Atlas.extend t y.val = AX.object.value y t :=
    (Atlas.extend_eq t y).trans (Atlas.value t y).symm
  have hf₀ : f (c x) = 0 := by
    rw [show f (c x) = Atlas.extend t x from congrArg (Atlas.extend t) (c.left_inv hx')]
    exact (hval ⟨x,hx⟩).trans ht
  have hg₀ : g (c x) = 0 := by
    funext j
    change Atlas.extend (IdealSequence.eqn b) (c.symm (c x)) = 0
    rw [c.left_inv hx']
    exact IdealSequence.zero p hx b
  have he' : components s a ∘ c.symm =ᶠ[𝓝 (c x)] f • g := by
    filter_upwards [(c.tendsto_symm hx').eventually (U.isOpen.eventually_mem hx)] with z hz''
    funext j
    rw [Subsingleton.elim j 0]
    exact (he ⟨c.symm z,hz''⟩).trans
      (congrArg (fun u => u * Atlas.extend (IdealSequence.eqn b) (c.symm z))
        (hval ⟨c.symm z,hz''⟩).symm)
  have hd := hf.differentiableAt.hasFDerivAt.smul hg.differentiableAt.hasFDerivAt
  have hzero : fderiv ℂ (components s a ∘ c.symm) (c x) = 0 := by
    rw [he'.fderiv_eq,hd.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    change f (c x) • fderiv ℂ g (c x) v + fderiv ℂ f (c x) v • g (c x) = 0
    rw [hf₀,hg₀,smul_zero,zero_smul,add_zero]
  obtain ⟨v,hv⟩ := (h.at_frame p a hx).2 (1 : H 1)
  change fderiv ℂ (components s a ∘ c.symm) (c x) v = 1 at hv
  rw [hzero] at hv
  exact zero_ne_one hv

end KT3.CI
end
#print axioms KT3.CI.simple_unit
