import ANNS.ChapterIII.SubmersionForm

/-! # Empty interior of the image of a compact set of critical points -/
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

variable {n m : ℕ} {F : H n → H m} {K : Set (H n)}

/-- A compact critical set cannot cover a target open set. -/
def Thin (n m : ℕ) : Prop :=
  ∀ (F : H n → H m) (K : Set (H n)), IsCompact K → AnalyticOnNhd ℂ F K →
    (∀ x ∈ K, ¬ Function.Surjective (fderiv ℂ F x)) → interior (F '' K) = ∅

end KT3.CI.Sard
end
#print axioms KT3.CI.Sard.Thin
