import OrientedCartesianData
import LocalLimit

/-! # Derivative of the boundary parametrization in angle-first coordinates -/
namespace KT3.Normal
open ANNS.BoxFormStokes ANNS.ChapterIII.ComplexTangent
open Function
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (g : H d × ℂ → E) (t : ℝ)

def circleLift (w : H d × ℝ) : H d × ℂ := (w.1,t • dir w.2)

theorem circle_derivative (p : H d × ℝ)
    (hd : DifferentiableAt ℝ g (p.1,t • dir p.2)) (v : Model (2*d)) :
    fderiv ℝ (g ∘ circleLift t ∘ Polar.angles d) ((Polar.angles d).symm p) v =
      fderiv ℝ g (p.1,t • dir p.2)
        ((Polar.angles d v).1,(Polar.angles d v).2 • (t • (Complex.I * dir p.2))) := by
  have h : HasDerivAt (fun l => t • dir l) (t • (Complex.I * dir p.2)) p.2 :=
    (dir_deriv p.2).const_smul t
  have hl := HasFDerivAt.prodMap p (hasFDerivAt_id (𝕜 := ℝ) p.1) h.hasFDerivAt
  change DifferentiableAt ℝ g (circleLift t p) at hd
  let A := Polar.angles d
  rw [show g ∘ circleLift t ∘ Polar.angles d = (g ∘ circleLift t) ∘ A from rfl,
    fderiv_comp _ (by rw [A.apply_symm_apply]; exact hd.comp _ hl.differentiableAt) A.differentiableAt,
    A.apply_symm_apply,ContinuousLinearEquiv.fderiv,
    fderiv_comp _ hd hl.differentiableAt]
  change fderiv ℝ g (circleLift t p) (fderiv ℝ (Prod.map id (fun l => t • dir l)) p (A v)) = _
  rw [hl.fderiv]
  rfl

end
end KT3.Normal
#print axioms KT3.Normal.circle_derivative
