module

public import ANNS.ChapterI.BoxFormStokes
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The signed polar Jacobian with passive base coordinates

The two leading real entries are the radius and angle, in that order.
Only the normal plane changes. Splitting and then reassembling the
coordinates conjugates the derivative and preserves its determinant.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 640000

namespace ANNS.BoxFormStokes.Polar

def prepend (n : ℕ) : (ℝ × (Fin n → ℝ)) ≃L[ℝ] Model n :=
  (Fin.consLinearEquiv ℝ (fun _ : Fin (n+1) => ℝ)).toContinuousLinearEquiv

def assemble (n : ℕ) : ((ℝ × ℝ) × (Fin n → ℝ)) ≃L[ℝ] Model (n+1) :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ (Fin n → ℝ)).trans
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (prepend n)).trans (prepend (n+1)))

variable {n : ℕ}

def polar : Model (n+1) → Model (n+1) :=
  assemble n ∘ Prod.map polarCoord.symm id ∘ (assemble n).symm

theorem polar_apply (x : Model (n+1)) :
    polar x = Fin.cons (α := fun _ => ℝ) (x 0 * Real.cos (x 1))
      (Fin.cons (α := fun _ => ℝ) (x 0 * Real.sin (x 1)) (fun i : Fin n => x i.succ.succ)) := by
  have h : (0 : Fin (n+1)).succ = 1 := by simp
  rw [← h]
  rfl

@[simp] theorem polar_zero (x : Model (n+1)) : polar x 0 = x 0 * Real.cos (x 1) := by
  rw [polar_apply,Fin.cons_zero]

@[simp] theorem polar_one (x : Model (n+1)) : polar x 1 = x 0 * Real.sin (x 1) := by
  rw [polar_apply,← show (0 : Fin (n+1)).succ = 1 by simp,Fin.cons_succ,Fin.cons_zero]

@[simp] theorem polar_base (x : Model (n+1)) (i : Fin n) :
    polar x i.succ.succ = x i.succ.succ := by
  rw [polar_apply,Fin.cons_succ,Fin.cons_succ]

theorem smooth : ContDiff ℝ ∞ (polar (n := n)) := by
  have h : ContDiff ℝ ∞ polarCoord.symm := by
    simp only [show ⇑polarCoord.symm =
      (fun p : ℝ × ℝ => (p.1 * Real.cos p.2,p.1 * Real.sin p.2)) from funext polarCoord_symm_apply]
    exact (contDiff_fst.mul (Real.contDiff_cos.comp contDiff_snd)).prodMk
      (contDiff_fst.mul (Real.contDiff_sin.comp contDiff_snd))
  exact (assemble n).contDiff.comp ((h.prodMap contDiff_id).comp (assemble n).symm.contDiff)

theorem jac (x : Model (n+1)) : (fderiv ℝ polar x).det = x 0 := by
  let L := assemble n
  let p := L.symm x
  let D := fderivPolarCoordSymm p.1
  let I := ContinuousLinearMap.id ℝ (Fin n → ℝ)
  have hg := HasFDerivAt.prodMap p (hasFDerivAt_polarCoord_symm p.1)
    (hasFDerivAt_id (𝕜 := ℝ) p.2)
  have he := L.hasFDerivAt.comp x (hg.comp x L.symm.hasFDerivAt)
  change (fderiv ℝ (L ∘ Prod.map polarCoord.symm id ∘ L.symm) x).det = _
  rw [he.fderiv]
  calc
    _ = LinearMap.det (D.toLinearMap.prodMap I.toLinearMap) :=
      LinearMap.det_conj _ L.toLinearEquiv
    _ = D.det * 1 := (LinearMap.det_prodMap D.toLinearMap I.toLinearMap).trans
      (congrArg (D.det * ·) (show LinearMap.det I.toLinearMap = 1 from LinearMap.det_id))
    _ = x 0 := (mul_one _).trans (det_fderivPolarCoordSymm p.1)

variable {x : Model (n+1)} {f : Model (n+1) → Model (n+1)}

theorem jac_comp (hf : DifferentiableAt ℝ f (polar x)) :
    (fderiv ℝ (f ∘ polar) x).det = x 0 * (fderiv ℝ f (polar x)).det := by
  rw [fderiv_comp x hf (smooth.differentiable (by simp) x),mul_comm,← jac x]
  exact LinearMap.det_comp _ _

theorem jac_comp_pos (hx : 0 < x 0) (hf : DifferentiableAt ℝ f (polar x))
    (hp : 0 < (fderiv ℝ f (polar x)).det) :
    0 < (fderiv ℝ (f ∘ polar) x).det := by
  rw [jac_comp hf]
  exact mul_pos hx hp

end ANNS.BoxFormStokes.Polar
#print axioms ANNS.BoxFormStokes.Polar.polar_apply
#print axioms ANNS.BoxFormStokes.Polar.smooth
#print axioms ANNS.BoxFormStokes.Polar.jac
#print axioms ANNS.BoxFormStokes.Polar.jac_comp
#print axioms ANNS.BoxFormStokes.Polar.jac_comp_pos
