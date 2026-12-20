module
public import PolarJacobian
public import ANNS.ChapterIII.PairedLebesgue

/-! # Normal coordinates with the radius and angle first -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 770000

namespace ANNS.BoxFormStokes.Polar
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry.Integration.Restriction

def baseVolume (d : ℕ) (n : ℕ) (h : d*2 = n) :
    {L : (Fin n → ℝ) ≃L[ℝ] H d // MeasurePreserving L volume volume} := by
  cases h
  exact ⟨Atlas.Paired.join d,paired_lebesgue d⟩

def baseLinear (d : ℕ) : (Fin (2*d) → ℝ) ≃L[ℝ] H d :=
  (baseVolume d _ (Nat.mul_comm _ _)).val

theorem baseLinear_volume (d : ℕ) : MeasurePreserving (baseLinear d) volume volume :=
  (baseVolume d _ (Nat.mul_comm _ _)).property

def angles (d : ℕ) : Model (2*d) ≃L[ℝ] H d × ℝ :=
  (prepend (2*d)).symm.trans
    ((ContinuousLinearEquiv.prodComm ℝ ℝ (Fin (2*d) → ℝ)).trans
      ((baseLinear d).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)))

theorem angles_volume (d : ℕ) : MeasurePreserving (angles d) volume volume := by
  have h : MeasurePreserving (prepend (2*d)).symm volume volume := by
    convert volume_preserving_piFinSuccAbove (fun _ : Fin (2*d+1) => ℝ) 0 using 1
    funext z
    exact Prod.ext rfl (Fin.removeNth_zero z |>.symm)
  have hs : MeasurePreserving (Prod.swap : ℝ × (Fin (2*d) → ℝ) → _) volume volume :=
    ⟨measurable_swap,Measure.prod_swap⟩
  exact ((baseLinear_volume d).prod (MeasurePreserving.id volume)).comp (hs.comp h)

def cartesian (d : ℕ) : Model (2*d+1) ≃L[ℝ] H d × ℂ :=
  (assemble (2*d)).symm.trans
    ((ContinuousLinearEquiv.prodComm ℝ (ℝ × ℝ) (Fin (2*d) → ℝ)).trans
      ((baseLinear d).prodCongr Complex.equivRealProdCLM.symm))

theorem cartesian_apply {d : ℕ} (w : Model (2*d+1)) :
    cartesian d w = ((angles d (Fin.tail w)).1,(w 0 : ℂ) + (w 1 : ℂ) * Complex.I) := by
  rw [← show (0 : Fin (2*d+1)).succ = 1 by simp]
  exact Prod.ext rfl (Complex.equivRealProdCLM_symm_apply (w 0,w (Fin.succ 0)))

theorem cartesian_polar {d : ℕ} (w : Model (2*d+1)) :
    cartesian d (polar w) =
      ((angles d (Fin.tail w)).1,w 0 • Complex.exp (((angles d (Fin.tail w)).2 : ℂ) * Complex.I)) := by
  rw [cartesian_apply,polar_zero,polar_one]
  have he : Fin.tail (Fin.tail (polar w)) = Fin.tail (Fin.tail w) :=
    funext fun j => polar_base w j
  have ht : (angles d (Fin.tail w)).2 = w 1 := by
    rw [← show (0 : Fin (2*d+1)).succ = 1 by simp]
    rfl
  refine Prod.ext (congrArg (baseLinear d) he) ?_
  dsimp only
  rw [ht,Complex.exp_ofReal_mul_I,Complex.real_smul,Complex.ofReal_mul,
    Complex.ofReal_mul,mul_add,mul_assoc]

end ANNS.BoxFormStokes.Polar
#print axioms ANNS.BoxFormStokes.Polar.angles_volume
#print axioms ANNS.BoxFormStokes.Polar.cartesian_polar
