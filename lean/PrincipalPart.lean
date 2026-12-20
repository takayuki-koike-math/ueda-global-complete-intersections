import ANNS.ChapterIII.FiberCircleFunctional
import Mathlib.Analysis.Complex.AbsMax

/-! Local circle estimates. R is a circle in the first coordinate and ρ is the
radius used to bound a principal part in the other chart. They need not agree. -/
namespace KT3.PrincipalPart
open ANNS.ChapterIII.FiberExpansion.Laurent Metric Complex
noncomputable section

/-- The coefficient a i is attached to the pole of order i+1. -/
def part (m : ℕ) (a : ℕ → ℂ) (w : ℂ) := ∑ i ∈ Finset.range m, a i * w⁻¹ ^ (i+1)

variable {m : ℕ} {a : ℕ → ℂ} {R ρ M : ℝ}

/-- The exterior estimate uses the reciprocal variable. No constant depends on m. -/
theorem exterior (hρ : 0 < ρ) (hb : ∀ z ∈ Loop ρ, ‖part m a z‖ ≤ M)
    {w : ℂ} (hw : ρ ≤ ‖w‖) : ‖part m a w‖ ≤ M := by
  let f (z : ℂ) := ∑ i ∈ Finset.range m, a i * z ^ (i+1)
  have hf : Differentiable ℂ f := by unfold f; fun_prop
  have hs (z : ℂ) (hz : z ∈ frontier (ball (0:ℂ) ρ⁻¹)) : ‖f z‖ ≤ M := by
    have hn := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hz)
    have hi : z⁻¹ ∈ Loop ρ := mem_sphere_zero_iff_norm.mpr (by rw [norm_inv,hn,inv_inv])
    simpa only [part,inv_inv,f] using hb _ hi
  have hi : w⁻¹ ∈ closure (ball (0:ℂ) ρ⁻¹) := by
    rw [closure_ball (0 : ℂ) (inv_pos.mpr hρ).ne', mem_closedBall,dist_zero_right,norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hρ hw
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hf.diffContOnCl hs hi

private theorem regular_constant (hR : 0 < R) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) : coefficient R g 0 = g 0 := by
  have h : (∮ z in C(0,R), (z - 0)⁻¹ • g z) = scale • g 0 := by
    apply circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (f := g) Set.countable_empty (mem_ball_self hR)
    · exact hg.continuousOn
    exact fun z hz => (hg z (ball_subset_closedBall hz.1)).differentiableAt
  simp only [coefficient,neg_zero,zpow_zero,one_mul,ANNS.AnnularCauchy.cauchy]
  rw [h,smul_eq_mul,← show scale = 2 * Real.pi * Complex.I from rfl,
    inv_mul_cancel_left₀ scale_ne]

/-- Adding any finite principal part does not change the constant term. -/
theorem constant_term (hR : 0 < R) {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) (m : ℕ) (a : ℕ → ℂ) :
    coefficient R (fun z => part m a z + g z) 0 = g 0 := by
  let V : C(↥(Loop R),ℂ) := monomial hR (-1) *
    ⟨fun z => g z.val, (hg.continuousOn.mono sphere_subset_closedBall).domRestrict⟩
  let P : C(↥(Loop R),ℂ) := ∑ i ∈ Finset.range m,
    a i • monomial hR (-1 - (↑(i+1 : ℕ) : ℤ))
  have hp : integrate hR P = 0 := by
    unfold P
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul,integrate_monomial,ite_eq_right (by omega),smul_zero]
  have hv : integrate hR V = coefficient R g 0 := by
    apply integrate_eq
    intro z hz
    change z ^ (-1:ℤ) * g z = _
    simp
  have he : integrate hR (P + V) = coefficient R (fun z => part m a z + g z) 0 := by
    apply integrate_eq
    intro z hz
    rw [ContinuousMap.add_apply, mul_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [P,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,part,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change a i * z ^ (-1 - (↑(i+1 : ℕ) : ℤ)) = _
      rw [zpow_sub₀ (nz hR hz),zpow_natCast,div_eq_mul_inv,inv_pow,neg_zero,zero_sub]
      ring
    · change z ^ (-1:ℤ) * g z = _
      simp
  rw [← he,map_add,hp,zero_add,hv,regular_constant hR hg]

/-- On one overlap, g is the holomorphic extension of the difference of
principal parts. The base point in the other chart is allowed to vary with z. -/
theorem overlap_bound (hR : 0 < R) (hρ : 0 < ρ) {g w : ℂ → ℂ} {τ : ℂ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R)) (ht : ‖τ‖ = 1)
    (b : ℂ → ℕ → ℂ) (hw : ∀ z ∈ Loop R, ρ ≤ ‖w z‖)
    (hb : ∀ z ∈ Loop R, ∀ y ∈ Loop ρ, ‖part m (b z) y‖ ≤ M)
    (he : ∀ z ∈ Loop R, g z = τ * part m (b z) (w z) - part m a z) :
    ‖g 0‖ ≤ M := by
  have hu (z : ℂ) (hz : z ∈ Loop R) : ‖part m a z + g z‖ ≤ M := by
    rw [he z hz,add_comm,sub_add_cancel,norm_mul,ht,one_mul]
    exact exterior hρ (hb z hz) (hw z hz)
  simpa only [constant_term hR hg,neg_zero,zpow_zero,mul_one] using coefficient_bound hR 0 hu

/-- Pointwise form of the inner-to-outer estimate. A bound on the mixed
overlaps suffices even when the original charts are open. -/
theorem inner_to_outer {X J : Type} {U V : J → Set X} {H : ℝ}
    (cover : ∀ x, ∃ k, x ∈ V k)
    (h : J → X → ℂ) (τ γ : J → J → X → ℂ)
    (inner : ∀ k, ∀ x ∈ V k, ‖h k x‖ ≤ H)
    (overlap : ∀ j k, ∀ x ∈ U j ∩ V k, ‖τ j k x‖ = 1 ∧
      h j x = τ j k x * h k x + γ j k x ∧ ‖γ j k x‖ ≤ M) :
    ∀ j, ∀ x ∈ U j, ‖h j x‖ ≤ H + M := by
  intro j x hx
  obtain ⟨k,hk⟩ := cover x
  obtain ⟨ht,he,hg⟩ := overlap j k x ⟨hx,hk⟩
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_mul,ht,one_mul]
  exact add_le_add (inner k x hk) hg

end
end KT3.PrincipalPart

#print axioms KT3.PrincipalPart.exterior
#print axioms KT3.PrincipalPart.constant_term
#print axioms KT3.PrincipalPart.overlap_bound
#print axioms KT3.PrincipalPart.inner_to_outer
