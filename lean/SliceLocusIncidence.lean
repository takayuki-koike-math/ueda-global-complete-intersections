import SliceLocusRank

/-! # The slice incidence and the stability of a surjective differential -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open Descent Descent.Frame AnalyticGeometry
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

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {n r N : ℕ} {p : Y} {x : X} {U V W : Opens X}
    {M : Modules.Mod AX.object.space.toRingedSpace}

theorem continuous_sliceProjection : Continuous (sliceProjection (r := r)) := by
  let L := StrongDual.smulRightL ℂ (H (r+1)) (H r) (ContinuousLinearMap.proj 0)
  have he : sliceProjection (r := r) = fun v => sliceProjection 0 - L v := by
    funext v
    apply ContinuousLinearMap.ext
    intro z
    funext j
    change z j.succ - v j * z 0 = (z j.succ - 0 * z 0) - z 0 * v j
    ring
  rw [he]
  exact continuous_const.sub L.continuous

theorem continuousAt_constraints (s : Fin (r+1) → Frame.sec M ⊤) (a : Frame M U)
    {q : X × H r} (h : q.1 ∈ U) :
    ContinuousAt (fun p : X × H r => constraints s p.2 a p.1) q :=
  (continuous_sliceProjection.comp continuous_snd).continuousAt.clm_apply
    ((components_good s a h).continuousAt.comp continuousAt_fst)

theorem closed_incidence (s : Fin (r+1) → Frame.sec M ⊤) (hM : Modules.Invertible M) :
    IsClosed {q : X × H r | q.1 ∈ locus s q.2} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  obtain ⟨U,h,⟨a⟩⟩ := slice_frame hM q.1
  have hn : constraints s q.2 a q.1 ≠ 0 := mt (mem_locus_iff s q.2 a h).mpr hq
  filter_upwards [continuousAt_fst (U.isOpen.mem_nhds h),
    (continuousAt_constraints s a (q := q) h).eventually_ne hn] with p hp hz
  exact mt (mem_locus_iff s p.2 a hp).mp hz

/-- Fix a right inverse at the center, and keep the determinant of the
resulting square map nonzero nearby. -/
theorem eventually_surj {T : Type} [TopologicalSpace T] {x : T}
    {F : T → H N →L[ℂ] H r} (h : ContinuousAt F x) (hs : Function.Surjective (F x)) :
    ∀ᶠ y in 𝓝 x, Function.Surjective (F y) := by
  obtain ⟨u,hu⟩ := (F x).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  let D := fun y => (F y).comp u.toContinuousLinearMap
  have hc : ContinuousAt (fun y => LinearMap.det (D y).toLinearMap) x :=
    ContinuousLinearMap.continuous_det.continuousAt.comp (h.clm_comp continuousAt_const)
  have hn : LinearMap.det (D x).toLinearMap ≠ 0 := by
    change LinearMap.det ((F x).toLinearMap.comp u) ≠ 0
    rw [hu,LinearMap.det_id]
    exact one_ne_zero
  filter_upwards [hc.eventually_ne hn] with y hy
  intro z
  obtain ⟨t,ht⟩ := (LinearMap.equivOfDetNeZero (D y).toLinearMap hy).surjective z
  exact ⟨u t,ht⟩

end KT3.CI
end
#print axioms KT3.CI.continuous_sliceProjection
#print axioms KT3.CI.continuousAt_constraints
#print axioms KT3.CI.closed_incidence
#print axioms KT3.CI.eventually_surj
