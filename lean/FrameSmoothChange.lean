import FrameSmoothMatrix
import FrameSmoothWeight
import FrameTransitionMap
import ANNS.ChapterIII.PairedAtlas

/-! # Smoothness of the bundle change of coordinates in display charts -/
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

theorem changeMap_smooth :
    ContDiffOn ℝ ∞ (changeMap a b σ τ ∘ a.e.symm) (a.cut b.base).domain.carrier := by
  apply smooth_of_entries
  intro v k
  exact column_smooth a b (vector (v ∘ τ)) (σ.symm k).1
    ((exteriorBasis a.dim).coord (code (σ.symm k).2.1 (σ.symm k).2.2))

theorem changeMap_paired :
    ContDiffOn ℝ ∞ (changeMap a b σ τ ∘ a.e.symm ∘ Atlas.Paired.join a.dim)
      (Atlas.Paired.join a.dim ⁻¹' (a.cut b.base).domain.carrier) :=
  (changeMap_smooth a b σ τ).comp (Atlas.Paired.join a.dim).contDiff.contDiffOn
    (fun _ hz => hz)

theorem changeMap_contMDiffOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X]
    (ha : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,H a.dim) ∞ a.e a.base) :
    ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,(Fin t → ℂ) →L[ℂ] (Fin r → ℂ)) ∞
      (changeMap a b σ τ) ((a.base : Set X) ∩ b.base) := by
  have h := contMDiffOn_iff_contDiffOn.mpr (changeMap_smooth a b σ τ)
  have hm : MapsTo a.e ((a.base : Set X) ∩ b.base) (a.cut b.base).domain.carrier :=
    fun _ hx => (a.cut b.base).to_domain hx
  refine (h.comp (ha.mono inter_subset_left) hm).congr fun x hx => ?_
  simp only [Function.comp_apply,a.e.left_inv (a.source hx.1)]

end
end KT3.FrameTransition
#print axioms KT3.FrameTransition.changeMap_smooth
#print axioms KT3.FrameTransition.changeMap_paired
#print axioms KT3.FrameTransition.changeMap_contMDiffOn
