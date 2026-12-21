import FrameSmoothChange

/-! # Smooth transition maps for the real manifold of a pure complex atlas -/
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Hodge Hodge.DisplayProbe
open Bidegree FiberHodge ComplexTangent Bundle Set
open scoped ContDiff Manifold
namespace KT3.FrameTransition
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6500
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 230000

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {s p q r t : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H s) V)]
    {P : Presentation A V s} (a b : P.Display)
    (σ : Slot a.dim s p q ≃ Fin r) (τ : Slot b.dim s p q ≃ Fin t)
    {m : ℕ} (h : A.Pure m)

open Atlas.Paired

theorem display_smooth :
    letI := charted h
    ContMDiffOn 𝓘(ℝ,Model m) 𝓘(ℝ,H a.dim) ∞ a.e a.base := by
  let := charted h
  intro x hx
  have hg : A.Good a.e x := Atlas.good_chart a.admitted (a.source hx)
  have ha := (Atlas.good_iff (h.admitted x) (h.mem x)).mp hg
  have h' := (ha.contDiffAt (n := ∞)).restrict_scalars ℝ
  have he : join m (Atlas.Paired.coord h x x) = h.coord x x := (join m).apply_symm_apply _
  rw [← he] at h'
  refine ContMDiffAt.contMDiffWithinAt ?_
  exact _root_.contMDiffAt_iff.mpr ⟨hg.continuousAt,
    (h'.comp _ (join m).contDiff.contDiffAt).contDiffWithinAt⟩

/-- Source followed by destination agrees with the order in VectorBundleCore. -/
theorem changeMap_smooth_atlas :
    letI := charted h
    ContMDiffOn 𝓘(ℝ,Model m) 𝓘(ℝ,(Fin t → ℂ) →L[ℂ] (Fin r → ℂ)) ∞
      (changeMap a b σ τ) ((b.base : Set X) ∩ a.base) := by
  let := charted h
  rw [Set.inter_comm]
  exact changeMap_contMDiffOn a b σ τ (display_smooth a h)

include h in
theorem changeMap_continuous :
    ContinuousOn (changeMap a b σ τ) ((b.base : Set X) ∩ a.base) := by
  let := charted h
  exact (changeMap_smooth_atlas a b σ τ h).continuousOn

end
end KT3.FrameTransition
#print axioms KT3.FrameTransition.display_smooth
#print axioms KT3.FrameTransition.changeMap_smooth_atlas
#print axioms KT3.FrameTransition.changeMap_continuous
