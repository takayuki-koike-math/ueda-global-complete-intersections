import Solution
import Truncation
import FlatGerm

/-!
# Passing from finite order to exact transition functions in §4.3

The estimates may be germwise, with a different neighborhood for each
order. Only the analytic solution, not the family of finite inverses,
needs a single germ of convergence.
-/
namespace KT3.Laurent
open Filter Asymptotics
open scoped Topology
noncomputable section

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : J → ℕ → ℂ} {C ρ : ℝ} {D : ChartPair E J} {u v : E → ℂ}

theorem UniformEstimate.exact_transition (h : UniformEstimate f C ρ)
    (hC : 0 < C) (hρ : 0 < ρ)
    (stages : ∀ m : ℕ, 0 < m → D.Stage f m)
    (hj : Solution D.p D.left f D.w u) (hk : Solution D.p D.right f D.wk v) :
    ∀ᶠ x in 𝓝 D.p, D.t * v x = u x := by
  have hd : AnalyticAt ℂ (fun x => D.t * v x - u x) D.p :=
    (analyticAt_const.mul hk.analytic).sub hj.analytic
  suffices ∀ᶠ x in 𝓝 D.p, D.t * v x - u x = 0 from
    this.mono fun _ hx => sub_eq_zero.mp hx
  apply KT3.flat_germ hd
  intro m hm
  obtain ⟨a,b,ha,hb,hflat⟩ := (stages m hm).approximation
  have hleft := h.inverse_sub_finite hC hρ D.left hj.analytic hj.zero hj.equation ha
  have hright := h.inverse_sub_finite hC hρ D.right hk.analytic hk.zero hk.equation hb
  refine (((hright.const_mul_left D.t).add hflat).sub hleft).congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun x => by ring

/-- In the convention ε_j = 1/u_j the frame relation holds away from Y. -/
theorem reciprocal_frame (ht : ‖D.t‖ = 1)
    (hg : ∀ᶠ x in 𝓝 D.p, D.t * v x = u x) :
    ∀ᶠ x in 𝓝 D.p, v x ≠ 0 → (v x)⁻¹ = D.t * (u x)⁻¹ := by
  have hn : D.t ≠ 0 := norm_ne_zero_iff.mp (by rw [ht]; exact one_ne_zero)
  filter_upwards [hg] with x hx
  intro _
  rw [← hx,mul_inv,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

/-- Combining the restricted geometric bound with Lemma 2.4 data
constructs both analytic inverse germs and proves their exact gluing. -/
theorem PowerBound.linearize_pair [FiniteDimensional ℂ E] {S : Set (ChartPair E J)}
    (h : PowerBound S C ρ) (hC : 0 < C) (hρ : 0 < ρ)
    (stages : ∀ m : ℕ, 0 < m → ∀ A ∈ S, A.Stage f m)
    (hD : D ∈ S) (hl : RegularFamily D.p D.left f) (hr : RegularFamily D.p D.right f) :
    ∃ u v : E → ℂ, Solution D.p D.left f D.w u ∧ Solution D.p D.right f D.wk v ∧
      (∀ᶠ x in 𝓝 D.p, D.t * v x = u x) ∧
      (∀ᶠ x in 𝓝 D.p, D.wk x ≠ 0 → (v x)⁻¹ = D.t * (u x)⁻¹) := by
  have hu := h.apply_stages stages
  obtain ⟨u,hj⟩ := hu.solution hC hρ D.hw D.hw0 hl
  obtain ⟨v,hk⟩ := hu.solution hC hρ D.right_coordinate.1 D.right_coordinate.2 hr
  have hg := hu.exact_transition hC hρ (fun m hm => stages m hm D hD) hj hk
  refine ⟨u,v,hj,hk,hg,?_⟩
  filter_upwards [reciprocal_frame D.unit hg,hk.divisor] with x hx hdiv
  exact fun hw => hx (mt hdiv.mp hw)

end
end KT3.Laurent

#print axioms KT3.Laurent.UniformEstimate.exact_transition
#print axioms KT3.Laurent.reciprocal_frame
#print axioms KT3.Laurent.PowerBound.linearize_pair
