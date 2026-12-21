import ANNS.ChapterIII.SmoothExteriorWeights
import ANNS.ChapterIII.FormEntries
import ANNS.ChapterIII.ColumnCoordinates

/-! # Smoothness of the tensor product transition coefficients on a display overlap -/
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

theorem column_smooth (v : FiberHodge.Coeff b.dim s) (i : Fin s)
    (d : Alg a.dim →ₗ[ℂ] ℂ) :
    ContDiffOn ℝ ∞ (fun z => d (∑ l, a.coefficient b i l (a.e.symm z) •
      Bidegree.back (Jacobian.hol (a.coords b) (a.e (a.e.symm z))) (v l)))
      (a.cut b.base).domain.carrier := by
  have hs := (a.cut b.base).substitution b inf_le_right
  simp only [map_sum,map_smul,smul_eq_mul]
  refine ContDiffOn.sum fun l _ => ?_
  have hc : ContDiffOn ℝ ∞ (a.coefficient b i l ∘ a.e.symm) (a.cut b.base).domain.carrier :=
    fun z hz => (((a.cut b.base).analytic_coeff b inf_le_right i l z hz).contDiffAt.restrict_scalars
      ℝ).contDiffWithinAt
  refine hc.mul ((hs.weight_smooth (v l) d).congr fun z hz => ?_)
  rw [a.e.right_inv hz.1]
  rfl

end
end KT3.FrameTransition
#print axioms KT3.FrameTransition.column_smooth
