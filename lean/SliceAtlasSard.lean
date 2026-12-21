import SliceAtlasSardZero
import SliceRadialSard

/-! # Analytic Sard theorem in arbitrary dimensions, in the form needed by §3

If the image contained an open set, Baire gives a nonempty compact
critical subset with large local images. At positive rank, fix one
coordinate of the target and apply induction on the corresponding
source fiber. At rank zero the analytic Taylor argument applies.
-/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Classical Topology
noncomputable section
namespace KT3.CI.Sard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536


theorem thin (n m : ℕ) : Thin n m := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    intro F K hk ha hc
    by_contra h
    obtain ⟨J,hs,hne,hj,hl⟩ := large_subset hk ha.continuousOn h
    have ha' : AnalyticOnNhd ℂ F J := ha.mono hs
    have hc' : ∀ x ∈ J, ¬ Function.Surjective (fderiv ℂ F x) := fun x hx => hc x (hs hx)
    apply zero ih hj ha' hc' hl hne
    intro x hx
    by_contra hd
    obtain ⟨U,hu,he⟩ := nonzero ih hj ha' hc' hx hd
    exact hl x hx U hu he

theorem nowhere_dense {n m : ℕ} {F : H n → H m} {K : Set (H n)}
    (hk : IsCompact K) (ha : AnalyticOnNhd ℂ F K)
    (hc : ∀ x ∈ K, ¬ Function.Surjective (fderiv ℂ F x)) :
    IsNowhereDense (F '' K) := by
  rw [IsNowhereDense,(hk.image_of_continuousOn ha.continuousOn).isClosed.closure_eq]
  exact thin n m F K hk ha hc

end KT3.CI.Sard
end
#print axioms KT3.CI.Sard.thin
#print axioms KT3.CI.Sard.nowhere_dense
