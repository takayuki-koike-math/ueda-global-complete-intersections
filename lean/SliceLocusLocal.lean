import SliceLocusBranch

/-! # At a regular point the selected component has the full slice germ -/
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

/-- Pull a convex piece of the linear slice back through the submersion
chart. Its connectedness ensures that restricting to the chosen component
does not introduce any further local equations. -/
theorem regular_near_branch [Nonempty Y] (i : A.object ⟶ AX.object)
    (bx : AX.Pure (n+r)) (s : Fin (r+1) → Frame.sec M ⊤) (v : H r) (a : Frame M W)
    (hw : x ∈ W) (hx : x ∈ branch i s v)
    (hd : Function.Surjective (fderiv ℂ (constraints s v a ∘ (bx.coord x).symm) (bx.coord x x))) :
    ∀ᶠ z in 𝓝 x, z ∈ branch i s v ↔ z ∈ locus s v := by
  have hz := (mem_locus_iff s v a hw).mp (branch_subset i s v hx)
  obtain ⟨c,_,hc,hs,_,heq⟩ := LocalChoice.vector_chart bx (W.isOpen.mem_nhds hw)
    (constraints_good s v a hw) hz hd
  obtain ⟨ρ,hρ,ht⟩ := Metric.mem_nhds_iff.mp (c.open_target.mem_nhds (c.map_source hc))
  let L := (Slice.last n r).restrictScalars ℝ
  let B := Metric.ball (c x) ρ ∩ (LinearMap.ker L.toLinearMap : Set (H (n+r)))
  have hB : Convex ℝ B := (convex_ball _ _).inter (LinearMap.ker L.toLinearMap).convex
  have hm : B ⊆ c.target := fun _ h => ht h.1
  have hp := hB.isPreconnected.image c.symm (c.continuousOn_symm.mono hm)
  have h₀ : x ∈ c.symm '' B :=
    ⟨c x,⟨Metric.mem_ball_self hρ,(heq x hc).trans hz⟩,c.left_inv hc⟩
  have hsub : c.symm '' B ⊆ locus s v := by
    rintro _ ⟨z,hz',rfl⟩
    have hy := c.map_target (hm hz')
    apply (mem_locus_iff s v a (hs hy)).mpr
    rw [← heq _ hy,c.right_inv (hm hz')]
    exact hz'.2
  have hbr : c.symm '' B ⊆ branch i s v := by
    rw [branch,connectedComponentIn_eq hx]
    exact hp.subset_connectedComponentIn h₀ hsub
  filter_upwards [c.open_source.eventually_mem hc,
    (c.continuousAt hc).eventually (Metric.ball_mem_nhds (c x) hρ)] with z hz' hb
  refine ⟨fun h => branch_subset i s v h,fun hl => hbr ⟨c z,⟨hb,?_⟩,c.left_inv hz'⟩⟩
  exact (heq z hz').trans ((mem_locus_iff s v a (hs hz')).mp hl)

end KT3.CI
end
#print axioms KT3.CI.regular_near_branch
