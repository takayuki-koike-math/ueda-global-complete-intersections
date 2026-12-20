module

public import ANNS.ChapterI.ChartTangentMaps

/-! # The real differential of a smooth transition, as a linear equivalence -/

@[expose] public section
noncomputable section
open scoped Manifold ContDiff
namespace ANNS.ChartTangentMaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (c d : OpenPartialHomeomorph M E)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    {z : E} (hz : z ∈ c.target) (hx : c.symm z ∈ d.source)

def changeEquiv : E ≃L[ℝ] E :=
  (inverseTangentEquiv c hc hz).trans ((chart_mdifferentiable d hd).mfderiv hx)

theorem changeEquiv_eq :
    fderiv ℝ (d ∘ c.symm) z = (changeEquiv c d hc hd hz hx).toContinuousLinearMap := by
  have H := mfderiv_comp z ((chart_mdifferentiable d hd).mdifferentiableAt hx)
    ((chart_mdifferentiable c hc).mdifferentiableAt_symm hz)
  rw [mfderiv_eq_fderiv] at H
  exact H

end ANNS.ChartTangentMaps

#print axioms ANNS.ChartTangentMaps.changeEquiv_eq
