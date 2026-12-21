import ResiduePatchCover

/-! # Residue charts retaining the chosen local generator of the ideal -/

open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexTangent
open KT3.IdealSequence
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6300
set_option maxHeartbeats 730000
set_option synthInstance.maxHeartbeats 170000

namespace KT3.ResidueStalks.Patch
open AnalyticGeometry.Adjunction VolumeFrame
noncomputable section

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {d : ℕ}
    {i : A.object ⟶ AX.object} {U V : Opens X} {x q : X}

theorem prescribed_at (hi : ClosedEmbedding.Presentation i)
    (bx : AX.Pure (d+1)) (by' : A.Pure d) (p : Y) (hp : i.val.base p ∈ U)
    (a : Descent.Frame (sheaf i) U) :
    ∃ P : Patch i bx by', i.val.base p ∈ P.U ∧ P.q = i.val.base p ∧
      Atlas.extend (eqn P.a) =ᶠ[𝓝 (i.val.base p)] Atlas.extend (eqn a) := by
  let x : X := i.val.base p
  have hw : ∃ w : H (d+1), grad bx x (Atlas.extend (eqn a)) x w ≠ 0 := by
    by_contra! h
    exact grad_ne hi bx by' p hp a (ContinuousLinearMap.ext h)
  obtain ⟨w,hw⟩ := hw
  have hg := (grad_good bx (Atlas.extend_good (eqn a) hp) (bx.mem x)).clm_apply
    (Atlas.good_const w)
  have hn : ∀ᶠ z in 𝓝 x, grad bx x (Atlas.extend (eqn a)) z w ≠ 0 :=
    hg.continuousAt.eventually_ne hw
  obtain ⟨S,hs,ho,hx⟩ := mem_nhds_iff.mp hn
  let W := Tangent.window by' p
  let R : Opens X := ⟨(i.val.base '' (W : Set Y)ᶜ)ᶜ,
    (hi.closed.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩
  have hr : x ∈ R := by
    rintro ⟨y,hy,he⟩
    have e : y = p := hi.closed.injective he
    exact hy (e.symm ▸ (show p ∈ W from by'.mem p))
  let T : Opens X := U ⊓ Tangent.window bx x ⊓ ⟨S,ho⟩ ⊓ R
  have h : T ≤ U := fun _ hz => hz.1.1.1
  refine ⟨⟨T,shrink a h,x,p,w,fun _ hz => hz.1.1.2, ?_, ?_⟩,⟨⟨⟨hp,bx.mem x⟩,hx⟩,hr⟩,rfl,eqn_shrink a h ⟨⟨⟨hp,bx.mem x⟩,hx⟩,hr⟩⟩
  · intro y hy
    change i.val.base y ∈ T at hy
    by_contra hbad
    exact hy.2 ⟨y,hbad,rfl⟩
  · intro y hy
    rw [grad_shrink bx a h hy hy.1.1.2]
    exact hs hy.1.2

end
end KT3.ResidueStalks.Patch
#print axioms KT3.ResidueStalks.Patch.prescribed_at
