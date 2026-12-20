import ResidueChange
import LaurentUpdate
import LogCoeff
import Mathlib.Tactic.FieldSimp

/-! # The coefficients of the inverse negative power, v5 (4.4) and (4.5)

Write w = ξ S(ξ), S=1+A. For the formal inverse u(w), the quotient w/u
is S(u(w)). We calculate the ordinary series w^m/(m u(w)^m) and then
clear denominators to give a finite jet identity in the original parameter ξ.
-/

namespace KT3.Laurent
open PowerSeries
noncomputable section
variable {A u : PowerSeries ℂ} {m l : ℕ}

/-- The regularized series w^m/(m u(w)^m). -/
def regularized (A u : PowerSeries ℂ) (m : ℕ) : PowerSeries ℂ :=
  C (m : ℂ)⁻¹ * ((1 + A).subst u)^m

def jetCoeff (A : PowerSeries ℂ) (m i : ℕ) : ℂ :=
  if i < m then principalCoeff A m (m-i) else constantTerm A m

theorem normalized (hA : coeff 0 A = 0) : constantCoeff (1+A) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply] at hA
  simp [hA]

theorem inverse_exists (hA : coeff 0 A = 0) :
    ∃ u : PowerSeries ℂ, HasSubst u ∧ u.subst (X * (1+A)) = X ∧ u * (1+A).subst u = X := by
  let W := X * (1+A)
  have h0 : constantCoeff W = 0 := by simp [W]
  have h1 : IsUnit (coeff 1 W) := by
    have he : coeff 1 W = 1 := by
      rw [show W = (1+A)*X from mul_comm _ _, KT3.Residue.shift (1+A) 0,
        coeff_zero_eq_constantCoeff_apply,normalized hA]
    rw [he]
    exact isUnit_one
  have hs := HasSubst.substInvOfIsUnit W h1
  refine ⟨W.substInvOfIsUnit h1,hs,subst_substInvOfIsUnit_left W h0 h1,?_⟩
  have h := subst_substInvOfIsUnit_right W h0 h1
  unfold W at *
  rwa [subst_mul hs,subst_X hs] at h

theorem reg_subst (hu : HasSubst u) (he : u.subst (X * (1+A)) = X) (m : ℕ) :
    (regularized A u m).subst (X * (1+A)) = C (m : ℂ)⁻¹ * (1+A)^m := by
  have hw : HasSubst (X * (1+A)) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [regularized,subst_mul hw,subst_C,subst_pow hw,subst_comp_subst_apply hu hw,
    he,X_subst]
  rfl

/-- Coefficient extraction, including the constant term when l = 0. -/
theorem extract (hA : coeff 0 A = 0) (hu : HasSubst u)
    (he : u.subst (X * (1+A)) = X) (hlm : l ≤ m) :
    coeff (m-l) (regularized A u m) =
      (m : ℂ)⁻¹ * coeff (m-l) ((1+A)^l * KT3.Residue.jac (1+A)) := by
  have hs : constantCoeff (1+A) ≠ 0 := (normalized hA).trans_ne one_ne_zero
  have hp : (1+A)^m * ((1+A)⁻¹)^(m-l) = (1+A)^l := by
    conv => lhs; lhs; arg 2; rw [← Nat.add_sub_of_le hlm]
    rw [pow_add,mul_assoc,← mul_pow,PowerSeries.mul_inv_cancel _ hs,one_pow,mul_one]
  rw [← KT3.Residue.change_variable hs (regularized A u m) (m-l),reg_subst hu he,
    mul_assoc (C _) _ _,hp,mul_assoc,coeff_C_mul]

theorem principal_formula (hA : coeff 0 A = 0) (hu : HasSubst u)
    (he : u.subst (X * (1+A)) = X) (hl : 0 < l) (hlm : l ≤ m) :
    coeff (m-l) (regularized A u m) = principalCoeff A m l := by
  have hs : constantCoeff (1+A) ≠ 0 := (normalized hA).trans_ne one_ne_zero
  have hp := KT3.Residue.positive hs (m-l) l hl
  rw [← Nat.cast_add, Nat.sub_add_cancel hlm] at hp
  rw [extract hA hu he hlm,principalCoeff]
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hl.trans_le hlm).ne'
  have hl' : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  field_simp
  rw [mul_comm _ (l:ℂ)]
  exact hp

theorem constant_formula (hA : coeff 0 A = 0) (hu : HasSubst u)
    (he : u.subst (X * (1+A)) = X) (hm : 0 < m) :
    coeff m (regularized A u m) = constantTerm A m := by
  have hs : constantCoeff (1+A) ≠ 0 := (normalized hA).trans_ne one_ne_zero
  have hc := extract hA hu he (Nat.zero_le m)
  rw [Nat.sub_zero,pow_zero,one_mul,KT3.Residue.jac,map_add,coeff_one,
    ite_eq_right hm.ne',zero_add,map_add,derivative_one,zero_add,
    log_coeff A _ hA (PowerSeries.mul_inv_cancel _ hs) m hm,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hm.ne' : (m:ℂ) ≠ 0)] at hc
  exact hc

theorem formula (hA : coeff 0 A = 0) (hu : HasSubst u)
    (he : u.subst (X * (1+A)) = X) (hm : 0 < m) (i : ℕ) (hi : i ≤ m) :
    coeff i (regularized A u m) = jetCoeff A m i := by
  rw [jetCoeff]
  split
  · rename_i h
    simpa only [Nat.sub_sub_self hi] using
      principal_formula hA hu he (Nat.sub_pos_of_lt h) (Nat.sub_le m i)
  · have : i = m := by omega
    subst i
    exact constant_formula hA hu he hm

/-- The finite jet equality after clearing the pole. No analytic assumptions
or a pre-existing inverse series are required. -/
theorem cleared (hA : coeff 0 A = 0) (hm : 0 < m) :
    X^(m+1) ∣ C (m:ℂ)⁻¹ * (1+A)^m -
      ∑ i ∈ Finset.range (m+1), C (jetCoeff A m i) * (X * (1+A))^i := by
  obtain ⟨u,hu,he,_⟩ := inverse_exists hA
  have hp : X^(m+1) ∣ regularized A u m -
      ∑ i ∈ Finset.range (m+1), C (jetCoeff A m i) * X^i := by
    apply X_pow_dvd_iff.mpr
    intro i hi
    rw [map_sub,map_sum,formula hA hu he hm i (Nat.le_of_lt_succ hi),
      Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · rw [coeff_C_mul,coeff_X_pow_self,mul_one,sub_self]
    · intro j _ hj
      rw [coeff_C_mul,coeff_X_pow,ite_eq_right (Ne.symm hj),mul_zero]
  have hw : HasSubst (X * (1+A)) := HasSubst.of_constantCoeff_zero' (by simp)
  let σ : PowerSeries ℂ →ₐ[ℂ] PowerSeries ℂ := substAlgHom hw
  have es (f : PowerSeries ℂ) : σ f = f.subst (X * (1+A)) := by
    unfold σ
    rw [coe_substAlgHom]
  have hx : σ X = X * (1+A) := by rw [es, subst_X hw]
  have hc (c : ℂ) : σ (C c) = C c := by rw [es, subst_C]; rfl
  have hr : σ (regularized A u m) = C (m : ℂ)⁻¹ * (1+A)^m := by rw [es,reg_subst hu he]
  have hd := map_dvd σ hp
  simp only [map_sub, map_sum, map_pow, map_mul, hx, hc, hr] at hd
  exact dvd_trans (pow_dvd_pow_of_dvd (dvd_mul_right X (1+A)) _) hd

end
end KT3.Laurent

#print axioms KT3.Laurent.cleared

#print axioms KT3.Laurent.principal_formula
#print axioms KT3.Laurent.constant_formula
#print axioms KT3.Laurent.formula
