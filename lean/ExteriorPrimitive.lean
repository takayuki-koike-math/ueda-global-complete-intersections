import LocalCoefficient

/-! # The polar primitive in a trivialization of the divisor line

The numerator κ of the lifted representative precedes the closed
one-form u. After division by w this gives the clockwise boundary
convention used in the Serre comparison.
-/
namespace KT3.SerreTube
open ANNS.ScalarExteriorProduct Step2Flat Filter Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p : ℕ} {x : E}

theorem left_wedge_right (a u : Form E 1) (γ : Form E p) :
    wedge (left a γ) u = left a (wedge γ u) := by
  have h := left_anticomm u a γ
  rw [left_eq u, left_eq u, map_smul, pow_succ, mul_neg_one, neg_smul, neg_inj] at h
  ext v
  have he := congrArg (fun a : Form E (p+1+1) => a v) h
  simp only [ContinuousAlternatingMap.smul_apply, Complex.real_smul] at he
  exact mul_left_cancel₀ (by simp : (((-1 : ℝ)^p : ℝ) : ℂ) ≠ 0) he

/-- The residue convention is κ = dw ∧ γ, with u on the right. -/
theorem polar_boundary (w : ℂ) (dw u : Form E 1) (γ : Form E p) :
    wedge (w⁻¹ • left dw γ) u = w⁻¹ • left dw (wedge γ u) := by
  rw [← left_wedge_right, ← wedgeCLM_apply, map_smul, smul_apply]
  rfl

/-- The unwanted quotient-rule term vanishes by saturation of the
holomorphic degree. This also works where w is a unit. -/
theorem polar_differential {w : E → ℂ} {κ : E → Form E p} {W : Form E (p+1)}
    (hn : w x ≠ 0) (hw : DifferentiableAt ℝ w x) (hk : DifferentiableAt ℝ κ x)
    (htop : left (dc w x) (κ x) = 0) (hlift : extDeriv κ x = w x • W) :
    extDeriv (fun y => (w y)⁻¹ • κ y) x = W := by
  have he : κ =ᶠ[𝓝 x] fun y => w y • (w y)⁻¹ • κ y := by
    filter_upwards [hw.continuousAt.eventually_ne hn] with y hy
    ext v
    simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hy]
  have hd := he.extDeriv_eq
  have hz : (w x)⁻¹ • (0 : Form E (p+1)) = 0 := by
    ext v
    change (w x)⁻¹ * (0 : ℂ) = 0
    exact mul_zero _
  rw [hlift, extDeriv_complex_smul (u := fun y => (w y)⁻¹ • κ y) hw
    ((hw.inv hn).smul hk), left_smul_form,
    htop, hz, zero_add] at hd
  ext v
  exact mul_left_cancel₀ hn (congrArg (fun a : Form E (p+1) => a v) hd.symm)

/-- In these coordinates the exterior differential of the polar primitive
is exactly the exterior product used in the Serre integral. -/
theorem polar_product {w : E → ℂ} {κ : E → Form E p} {W : Form E (p+1)}
    {u : E → Form E 1} (hn : w x ≠ 0) (hw : DifferentiableAt ℝ w x)
    (hk : DifferentiableAt ℝ κ x) (hu : DifferentiableAt ℝ u x)
    (hc : extDeriv u x = 0) (htop : left (dc w x) (κ x) = 0)
    (hlift : extDeriv κ x = w x • W) :
    extDeriv (fun y => wedge ((w y)⁻¹ • κ y) (u y)) x = wedge W (u x) := by
  rw [d_wedge_closed (A := fun y => (w y)⁻¹ • κ y) hu ((hw.inv hn).smul hk) hc,
    polar_differential hn hw hk htop hlift]

end
end KT3.SerreTube

#print axioms KT3.SerreTube.polar_boundary
#print axioms KT3.SerreTube.polar_differential
#print axioms KT3.SerreTube.polar_product
