import ANNS.ChapterIII.DolbeaultContinuousD
import ANNS.ChapterI.HodgeFirstOrder

/-! # A real-coordinate first-order system for antiholomorphic derivatives -/
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.Hodge ANNS.EllipticLocal ANNS.CoordinatePDE
open scoped ContDiff Classical Topology
open Complex Filter Set

noncomputable section
namespace KT3.LocalDbar
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7500
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

open OneOne

variable {n m t u : ℕ} (Φ : Chart n ≃L[ℝ] H m) (A : Fin m → System.Map t u)

/-- Components of the complexified anti-holomorphic directions in any real chart. -/
def direction (j : Fin m) (i : Fin n) : ℂ :=
  ((Φ.symm (e j) i : ℂ) + I * (Φ.symm (I • e j) i : ℂ)) / 2

def first : System n t u 1 :=
  System.first 0 (fun i => ∑ j, direction Φ j i • A j)

theorem first_smooth {U : Set (Chart n)} : (first Φ A).Smooth U :=
  System.first_smooth _ _ (fun _ => contDiffOn_const)

theorem expand_dir (B : System.Map t u) (D : Chart n →L[ℝ] Fiber t)
    (v : Chart n) (k : Fin u) :
    B (D v) k = ∑ i, (v i : ℂ) * B (D (Pi.basisFun ℝ (Fin n) i)) k := by
  have h : D v = ∑ i, v i • D (Pi.basisFun ℝ (Fin n) i) := by
    simp_rw [← map_smul]
    rw [← map_sum]
    exact congrArg D ((Pi.basisFun ℝ (Fin n)).sum_repr v).symm
  rw [h,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.coe_smul,map_smul,Pi.smul_apply,smul_eq_mul]

theorem first_act {v : Chart n → Fiber t} {x : Chart n} (hv : DifferentiableAt ℝ v x)
    (k : Fin u) :
    (first Φ A).act v x k =
      ∑ j, (A j (fderiv ℝ v x (Φ.symm (e j))) k +
        I * A j (fderiv ℝ v x (Φ.symm (I • e j))) k) / 2 := by
  rw [first,System.first_act _ _ hv]
  simp only [Pi.zero_apply,zero_apply,zero_add,Finset.sum_apply,
    sum_apply,smul_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [expand_dir,expand_dir (A j) _ (Φ.symm (I • e j)),Finset.mul_sum,
    ← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold direction
  ring

/-- Chain rule in the chart, applied to a postcomposed fiber component. -/
theorem chart_deriv (B : System.Map t u) (k : Fin u)
    {v : Chart n → Fiber t} {y : Chart n} (hv : DifferentiableAt ℝ v y)
    {f : H m → ℂ} (hf : DifferentiableAt ℝ f (Φ y))
    (he : ∀ᶠ z in 𝓝 y, f (Φ z) = B (v z) k) (d : H m) :
    fderiv ℝ f (Φ y) d = B (fderiv ℝ v y (Φ.symm d)) k := by
  let b := (ContinuousLinearMap.proj k : Fiber u →L[ℝ] ℂ).comp (B.restrictScalars ℝ)
  have h : (f ∘ Φ) =ᶠ[𝓝 y] (b ∘ v) := he
  have hd := h.fderiv_eq (𝕜 := ℝ)
  rw [(hf.hasFDerivAt.comp y Φ.hasFDerivAt).fderiv,
    (b.hasFDerivAt.comp y hv.hasFDerivAt).fderiv] at hd
  have q := congrArg (fun w : Chart n →L[ℝ] ℂ => w (Φ.symm d)) hd
  change fderiv ℝ f (Φ y) (Φ (Φ.symm d)) = _ at q
  rwa [Φ.apply_symm_apply] at q

end KT3.LocalDbar
end
#print axioms KT3.LocalDbar.expand_dir
#print axioms KT3.LocalDbar.first_smooth
#print axioms KT3.LocalDbar.first_act
#print axioms KT3.LocalDbar.chart_deriv
