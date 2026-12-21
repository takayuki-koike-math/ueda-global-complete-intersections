import LocalDbarMatrix

/-! # The Dolbeault symbol in an arbitrary real chart

The (0,1) component detects every nonzero real covector.
-/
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


open OneOne HolBundle HolBundle.Presentation Hodge.DisplayProbe

variable {m n s a b t u : ℕ}
    (Φ : Chart n ≃L[ℝ] H m)
    (σ : Slot m s a b ≃ Fin t) (τ : Slot m s a (b+1) ≃ Fin u)

def covector (ξ : Chart n) : H m :=
  fun k => ∑ i, (ξ i : ℂ) * direction Φ k i

theorem principal (y ξ : Chart n) (v : Fiber t) :
    (base Φ σ τ).principal y ξ v = ∑ k, covector Φ ξ k • mult σ τ k v := by
  rw [base,first,System.first_principal]
  simp only [sum_apply,smul_apply,Finset.smul_sum,covector,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.coe_smul,smul_smul]

def realForm (ξ : Chart n) : H m →ₗ[ℝ] ℝ where
  toFun v := ∑ i, ξ i * Φ.symm v i
  map_add' := by
    intro v w
    simp only [map_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c v
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem covector_apply (ξ : Chart n) (k : Fin m) :
    covector Φ ξ k * 2 =
      (realForm Φ ξ (e k) : ℂ) + I * (realForm Φ ξ (I • e k) : ℂ) := by
  simp only [covector,direction,realForm,LinearMap.coe_mk,AddHom.coe_mk,ofReal_sum,
    ofReal_mul,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem covector_ne_zero {ξ : Chart n} (h : ξ ≠ 0) : covector Φ ξ ≠ 0 := by
  intro h0
  have he (k : Fin m) :
      realForm Φ ξ (e k) = 0 ∧ realForm Φ ξ (I • e k) = 0 := by
    have h1 := (covector_apply Φ ξ k).symm
    rw [h0,Pi.zero_apply,zero_mul] at h1
    exact ⟨by simpa using congrArg Complex.re h1,by simpa using congrArg Complex.im h1⟩
  have hz (v : H m) : realForm Φ ξ v = 0 := by
    have hs : v = ∑ k, v k • e k := by
      funext i
      simp [OneOne.e,Finset.sum_apply,Pi.single_apply]
    rw [hs,map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    conv_lhs => rw [← re_add_im (v k),add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
    rw [map_add,map_smul,map_smul,(he k).1,(he k).2,smul_zero,smul_zero,zero_add]
  apply h
  funext i
  have hi := hz (Φ (Pi.single i 1))
  simpa [realForm,Pi.single_apply] using hi

end KT3.LocalDbar
end
#print axioms KT3.LocalDbar.principal
#print axioms KT3.LocalDbar.covector_ne_zero
