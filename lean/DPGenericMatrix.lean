import DPLowerJacobian

/-! # §2.2. General linear combinations of a tuple at a simple base point -/
open Filter Set
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open scoped Topology Classical
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

namespace KT3.CI.DP.Down
noncomputable section
variable {m n r : ℕ}

def applyMatrix (A : Fin m → H n) : H n →L[ℂ] H m :=
  (Matrix.of A).mulVecLin.toContinuousLinearMap

theorem applyMatrix_apply (A : Fin m → H n) (x : H n) (i : Fin m) :
    applyMatrix A x i = ∑ k, A i k * x k := rfl

def RowRank (A : Fin m → H n) : Prop := Function.Surjective (applyMatrix A)

theorem RowRank.suffix {A : Fin (r+1) → H n} (h : RowRank A) (j : Fin (r+1)) :
    RowRank (fun k => A (suffixIndex j k)) := by
  intro v
  have hJ : Function.Injective (suffixIndex j) := by
    intro a b ha
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val ha))
  obtain ⟨x,hx⟩ := h (Function.extend (suffixIndex j) v 0)
  refine ⟨x,?_⟩
  funext k
  exact (congrFun hx (suffixIndex j k)).trans (hJ.extend_apply v 0 k)

variable (B : Matrix (Fin n) (Fin m) ℂ)

private theorem product_det_analytic (A : Fin m → H n) :
    AnalyticAt ℂ (fun M : Fin m → H n => (Matrix.of M * B).det) A := by
  simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul,Matrix.mul_apply,Matrix.of_apply]
  refine Finset.analyticAt_fun_sum _ (fun σ _ => analyticAt_const.mul ?_)
  refine Finset.analyticAt_fun_prod _ fun i _ => ?_
  refine Finset.analyticAt_fun_sum _ (fun k _ => AnalyticAt.mul ?_ analyticAt_const)
  let P : (Fin m → H n) →L[ℂ] H n := ContinuousLinearMap.proj (σ i)
  let Q : H n →L[ℂ] ℂ := ContinuousLinearMap.proj k
  exact (Q.comp P).analyticAt A

private theorem rowRank_of_det {A : Fin m → H n} (h : (Matrix.of A * B).det ≠ 0) :
    RowRank A := by
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  intro v
  obtain ⟨x,hx⟩ := hs v
  exact ⟨B.mulVec x,(Matrix.mulVec_mulVec x _ _).trans hx⟩

theorem isOpen_rowRank (m n : ℕ) : IsOpen {A : Fin m → H n | RowRank A} := by
  rw [isOpen_iff_mem_nhds]
  intro A h
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (show Function.Surjective (Matrix.of A).mulVec from h)
  have h0 : (Matrix.of A * B).det ≠ 0 := by rw [hB,Matrix.det_one]; exact one_ne_zero
  exact ((product_det_analytic B A).continuousAt.eventually_ne h0).mono
    (fun _ hd => rowRank_of_det B hd)

theorem dense_rowRank_of_nonempty {C : Fin m → H n} (h : RowRank C) :
    Dense {A : Fin m → H n | RowRank A} := by
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (show Function.Surjective (Matrix.of C).mulVec from h)
  intro A
  rw [mem_closure_iff_frequently]
  intro hn
  have he : (fun M => (Matrix.of M * B).det) =ᶠ[𝓝 A] fun _ => 0 := by
    filter_upwards [hn] with M hM
    exact by_contra fun hd => hM (rowRank_of_det B hd)
  have ha : AnalyticOnNhd ℂ (fun M => (Matrix.of M * B).det) univ :=
    fun M _ => product_det_analytic B M
  have hz : (Matrix.of C * B).det = 0 :=
    ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_univ
      (mem_univ A) he (mem_univ C)
  rw [hB,Matrix.det_one] at hz
  exact one_ne_zero hz

theorem dense_rowRank (r : ℕ) : Dense {A : Fin (r+1) → H (r+2) | RowRank A} := by
  let C : Fin (r+1) → H (r+2) := fun i j => if i.castSucc = j then 1 else 0
  apply dense_rowRank_of_nonempty (C := C)
  intro v
  refine ⟨Function.extend Fin.castSucc v 0,?_⟩
  funext i
  simp only [applyMatrix_apply,C,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  exact Fin.castSucc_injective _ |>.extend_apply v 0 i

theorem RowRank.fderiv_comp {d : ℕ} {A : Fin m → H n} (h : RowRank A)
    {f : H d → H n} {x : H d} (hf : Function.Surjective (fderiv ℂ f x)) :
    Function.Surjective (fderiv ℂ (applyMatrix A ∘ f) x) := by
  by_cases hd : DifferentiableAt ℂ f x
  · rw [((applyMatrix A).hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
    intro y
    obtain ⟨v,rfl⟩ := h y
    obtain ⟨z,rfl⟩ := hf v
    exact ⟨z,rfl⟩
  rw [fderiv_zero_of_not_differentiableAt hd] at hf
  intro y
  obtain ⟨v,rfl⟩ := h y
  obtain ⟨z,rfl⟩ := hf v
  exact ⟨0,(map_zero _).trans (map_zero (applyMatrix A)).symm⟩

def matrixOperator (m n : ℕ) : (Fin m → H n) →L[ℂ] H n →L[ℂ] H m :=
  LinearMap.toContinuousLinearMap
    { toFun := applyMatrix
      map_add' := by
        intro A C
        ext x i
        simp [applyMatrix_apply,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro c A
        ext x i
        simp [applyMatrix_apply,mul_assoc,Finset.mul_sum] }

theorem continuous_applyMatrix : Continuous (applyMatrix (m := m) (n := n)) :=
  (matrixOperator m n).continuous

end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.applyMatrix_apply
#print axioms KT3.CI.DP.Down.RowRank.suffix
#print axioms KT3.CI.DP.Down.isOpen_rowRank
#print axioms KT3.CI.DP.Down.dense_rowRank_of_nonempty
#print axioms KT3.CI.DP.Down.dense_rowRank
#print axioms KT3.CI.DP.Down.RowRank.fderiv_comp
#print axioms KT3.CI.DP.Down.continuous_applyMatrix
