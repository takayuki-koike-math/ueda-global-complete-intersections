module

public import NormalReflection

/-! # Length-preserving real-linear maps of the normal complex plane -/

@[expose] public section
noncomputable section
open Complex
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 720000
namespace ANNS.NormalTube.Plane

variable (D : ℂ →ₗ[ℝ] ℂ)

theorem det_formula :
    D.det = (D 1).re * (D I).im - (D I).re * (D 1).im := by
  rw [← LinearMap.det_toMatrix basisOneI,Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply,coe_basisOneI,coe_basisOneI_repr]
  rfl

theorem axes (hn : ∀ z, ‖D z‖ = ‖z‖) :
    (D.det = 1 ∨ D.det = -1) ∧ D I = D.det • (D 1 * I) := by
  have hs (z : ℂ) : (D z).re * (D z).re + (D z).im * (D z).im =
      z.re * z.re + z.im * z.im := by
    rw [← Complex.normSq_apply,← Complex.normSq_apply,← Complex.sq_norm,← Complex.sq_norm,hn]
  have h := hs 1
  have k := hs I
  have u := hs (1+I)
  simp only [map_add,add_re,add_im,one_re,one_im,I_re,I_im,one_mul,zero_mul,
    add_zero,zero_add] at h k u
  have ho : (D 1).re * (D I).re + (D 1).im * (D I).im = 0 := by
    linarith
  constructor
  · apply sq_eq_one_iff.mp
    rw [det_formula]
    calc
      _ = ((D 1).re * (D 1).re + (D 1).im * (D 1).im) *
            ((D I).re * (D I).re + (D I).im * (D I).im) -
            ((D 1).re * (D I).re + (D 1).im * (D I).im)^2 := by ring
      _ = 1 := by rw [h,k,ho]; norm_num
  · rw [det_formula]
    apply Complex.ext
    · simp only [real_smul,re_ofReal_mul,mul_I_re]
      linear_combination -(D I).re * h + (D 1).re * ho
    · simp only [real_smul,im_ofReal_mul,mul_I_im]
      linear_combination -(D I).im * h + (D 1).im * ho

theorem rotation_or_reflection (hn : ∀ z, ‖D z‖ = ‖z‖) :
    (D.det = 1 ∧ ∀ z, D z = z * D 1) ∨
    (D.det = -1 ∧ ∀ z, D z = conj z * D 1) := by
  obtain ⟨hd,he⟩ := axes D hn
  have hl (z : ℂ) : D z = z.re • D 1 + z.im • D I := by
    rw [← map_smul,← map_smul,← map_add]
    simp [real_smul]
  rcases hd with hd|hd
  · refine Or.inl ⟨hd,fun z => ?_⟩
    rw [hl,he,hd,one_smul,real_smul,real_smul]
    conv_rhs => rw [← re_add_im z]
    ring
  · refine Or.inr ⟨hd,fun z => ?_⟩
    rw [hl,he,hd,neg_one_smul,real_smul,real_smul]
    conv_rhs => rw [← re_add_im z]
    simp only [map_add,map_mul,conj_ofReal,conj_I]
    ring

theorem rotation (hn : ∀ z, ‖D z‖ = ‖z‖) (hd : 0 < D.det) (z : ℂ) :
    D z = z * D 1 := by
  rcases rotation_or_reflection D hn with h|h
  · exact h.2 z
  · exact False.elim ((not_lt_of_ge (by rw [h.1]; norm_num : D.det ≤ 0)) hd)

end ANNS.NormalTube.Plane
#print axioms ANNS.NormalTube.Plane.rotation_or_reflection
#print axioms ANNS.NormalTube.Plane.rotation
