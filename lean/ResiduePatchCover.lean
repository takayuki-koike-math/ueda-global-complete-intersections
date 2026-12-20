import ResiduePatch

/-! # Residue patches cover the ambient manifold

On the image, choose one transverse vector at the centre and shrink while
keeping this vector fixed. Closedness of the embedding removes the image
of the complement of a source chart. Off the image the transversality and
source requirements are vacuous.
-/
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

theorem eqn_shrink (a : Descent.Frame (sheaf i) U) (h : V ≤ U) (hx : x ∈ V) :
    Atlas.extend (eqn (shrink a h)) =ᶠ[𝓝 x] Atlas.extend (eqn a) := by
  have e : AX.object.space.presheaf.map (homOfLE h).op (eqn a) = eqn (shrink a h) :=
    eqn_res a h
  filter_upwards [V.isOpen.mem_nhds hx] with z hz
  exact (Atlas.extend_eq (eqn (shrink a h)) ⟨z,hz⟩).trans
    ((congrArg (fun s : AX.Ring V => s.val ⟨z,hz⟩) e.symm).trans
      (Atlas.extend_eq (eqn a) ⟨z,h hz⟩).symm)

theorem grad_shrink (bx : AX.Pure (d+1)) (a : Descent.Frame (sheaf i) U)
    (h : V ≤ U) (hx : x ∈ V) (hq : x ∈ (bx.coord q).source) :
    grad bx q (Atlas.extend (eqn (shrink a h))) x = grad bx q (Atlas.extend (eqn a)) x :=
  ((eqn_shrink a h hx).comp_tendsto ((bx.coord q).tendsto_symm hq)).fderiv_eq

/-- A fixed vector still detects the equation on a sufficiently small patch. -/
theorem transverse_at (hi : ClosedEmbedding.Presentation i)
    (bx : AX.Pure (d+1)) (by' : A.Pure d) (p : Y) (hp : i.val.base p ∈ U)
    (a : Descent.Frame (sheaf i) U) :
    ∃ P : Patch i bx by', i.val.base p ∈ P.U := by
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
  refine ⟨⟨T,shrink a h,x,p,w,fun _ hz => hz.1.1.2, ?_, ?_⟩,⟨⟨⟨hp,bx.mem x⟩,hx⟩,hr⟩⟩
  · intro y hy
    change i.val.base y ∈ T at hy
    by_contra hbad
    exact hy.2 ⟨y,hbad,rfl⟩
  · intro y hy
    rw [grad_shrink bx a h hy hy.1.1.2]
    exact hs hy.1.2

theorem exists_at [T2Space X] [SecondCountableTopology X] [Nonempty Y]
    (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (d+1)) (by' : A.Pure d) (x : X) :
    ∃ P : Patch i bx by', x ∈ P.U := by
  let F := RankDescent.Frames.ofRank (rank_one hi bx by')
  obtain ⟨j,hx⟩ := F.around x
  let a : Descent.Frame (sheaf i) (F.U j) := (F.e j).lineFrame
  by_cases h : x ∈ range i.val.base
  · obtain ⟨p,rfl⟩ := h
    exact transverse_at hi bx by' p hx a
  · let R : Opens X := ⟨(range i.val.base)ᶜ,hi.closed.isClosed_range.isOpen_compl⟩
    let T : Opens X := F.U j ⊓ Tangent.window bx x ⊓ R
    have k : T ≤ F.U j := fun _ hz => hz.1.1
    have hempty (y : Y) (hy : i.val.base y ∈ T) : False := hy.2 ⟨y,rfl⟩
    refine ⟨⟨T,shrink a k,x,Classical.arbitrary Y,0,fun _ hz => hz.1.2, ?_, ?_⟩,
      ⟨⟨hx,bx.mem x⟩,h⟩⟩
    · exact fun y hy => (hempty y hy).elim
    · exact fun y hy => (hempty y hy).elim

end
end KT3.ResidueStalks.Patch
#print axioms KT3.ResidueStalks.Patch.grad_shrink
#print axioms KT3.ResidueStalks.Patch.transverse_at
#print axioms KT3.ResidueStalks.Patch.exists_at
