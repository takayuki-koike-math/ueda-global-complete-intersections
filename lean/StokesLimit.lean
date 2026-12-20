import OrthogonalLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Proposition 4.1, Step 3

The first input of either integral pairs a one-form b with its conjugate
through π*(conj b − b). Thus the pairing is real-linear in this input.
U models the boundary values of the forms A and W the interior values of B.
The two Stokes identities, the integrated equations for A and B, convergence
in these normed spaces and the geometric residue limit are explicit inputs.
-/

namespace KT3
open Filter
open scoped Topology

variable {H U W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- At one fixed tube radius, record the numerical identities separately.
They may hold only on a tail, e.g. after choosing the small flat gauges. -/
structure TubeStokes (U W : Type*) [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (b : ℕ → H) where
  boundary : H →L[ℝ] U →L[ℝ] ℂ
  bulk : H →L[ℝ] W →L[ℝ] ℂ
  A : ℕ → U
  B : ℕ → W
  ξ : U
  limitA : Tendsto A atTop (𝓝 ξ)
  limitB : Tendsto B atTop (𝓝 0)
  boundaryB : ℕ → ℂ
  boundaryDA : ℕ → ℂ
  bulkDB : ℕ → ℂ
  equationA : ∀ᶠ n in atTop, boundary (b n) (A n) = boundaryB n - boundaryDA n
  exact_zero : ∀ᶠ n in atTop, boundaryDA n = 0
  stokes : ∀ᶠ n in atTop, boundaryB n = bulkDB n
  equationB : ∀ᶠ n in atTop, bulkDB n = -bulk (b n) (B n)

namespace TubeStokes

variable {b : ℕ → H} (T : TubeStokes U W b)

theorem balance :
    ∀ᶠ n in atTop, T.boundary (b n) (T.A n) = -T.bulk (b n) (T.B n) := by
  filter_upwards [T.equationA, T.exact_zero, T.stokes, T.equationB] with n ha hz hs hb
  rw [ha, hz, sub_zero, hs, hb]

private theorem pairing_limit (P : H →L[ℝ] U →L[ℝ] ℂ) {u : ℕ → U} {v : H} {x : U}
    (hv : Tendsto b atTop (𝓝 v)) (hx : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => P (b n) (u n)) atTop (𝓝 (P v x)) := by
  have hc : Continuous (fun z : H × U => P z.1 z.2) :=
    (P.continuous.comp continuous_fst).clm_apply continuous_snd
  exact (hc.tendsto (v,x)).comp (hv.prodMk_nhds hx)

/-- Cancel the same positive real factor on both sides. No estimate on
B divided by the norm of b is required. -/
theorem normalized_balance (hb : ∀ n, 0 < ‖b n‖) :
    ∀ᶠ n in atTop, T.boundary (‖b n‖⁻¹ • b n) (T.A n) =
      -T.bulk (‖b n‖⁻¹ • b n) (T.B n) := by
  filter_upwards [T.balance] with n he
  have hne : (‖b n‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb n).ne'
  apply mul_left_cancel₀ hne
  rw [map_smul, map_smul, smul_apply, smul_apply,
    Complex.real_smul, Complex.real_smul, Complex.ofReal_inv, mul_neg,
    mul_inv_cancel_left₀ hne, mul_inv_cancel_left₀ hne, he]

/-- Limit at the fixed radius, using continuity in both arguments. -/
theorem boundary_zero (hb : ∀ n, 0 < ‖b n‖) {v : H}
    (hv : Tendsto (fun n => ‖b n‖⁻¹ • b n) atTop (𝓝 v)) :
    T.boundary v T.ξ = 0 := by
  have hleft := pairing_limit T.boundary hv T.limitA
  have hright := (pairing_limit T.bulk hv T.limitB).neg
  rw [map_zero, neg_zero] at hright
  exact tendsto_nhds_unique (hleft.congr' (T.normalized_balance hb)) hright

end TubeStokes

/-- The oriented residue limit for the integral at a shrinking radius.
The two terms pair θ with the conjugate of v and with v, respectively. -/
theorem boundary_residue_value {F : ℝ → ℂ} {z p q : ℂ}
    (independent : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε = z)
    (residue : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (-(2 * (Real.pi : ℂ) * Complex.I) * (p - q))))
    (pairing : p = 1) (bidegree : q = 0) :
    z = -(2 * (Real.pi : ℂ) * Complex.I) := by
  rw [pairing, bidegree, sub_zero, mul_one] at residue
  exact tendsto_nhds_unique tendsto_const_nhds (residue.congr' independent)

namespace OrthogonalLimit

variable [InnerProductSpace ℂ H] [IsScalarTower ℝ ℂ H] {S : Submodule ℂ H} {η : ℕ → H}
  (L : OrthogonalLimit S η) (T : TubeStokes U W (L.b ∘ L.φ))

/-- Use the already selected subsequence from (4.14). -/
theorem boundary_zero : T.boundary L.v T.ξ = 0 := by
  apply T.boundary_zero (fun n => L.norm_b_pos (L.φ n))
  have cast (r : ℝ) (x : H) : (r : ℂ) • x = r • x := by
    simpa only [Complex.real_smul, mul_one, one_smul] using smul_assoc r (1 : ℂ) x
  simpa only [Function.comp_apply, ← Complex.ofReal_inv, cast] using L.limit

/-- Compare the fixed-radius zero with the shrinking-radius residue. -/
theorem stokes_contradiction {F : ℝ → ℂ} {p q : ℂ}
    (independent : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε = T.boundary L.v T.ξ)
    (residue : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (-(2 * (Real.pi : ℂ) * Complex.I) * (p - q))))
    (pairing : p = 1) (bidegree : q = 0) : False := by
  have he := boundary_residue_value independent residue pairing bidegree
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero))
    (he.symm.trans (L.boundary_zero T))

end OrthogonalLimit
end KT3

#print axioms KT3.TubeStokes.balance
#print axioms KT3.TubeStokes.normalized_balance
#print axioms KT3.TubeStokes.boundary_zero
#print axioms KT3.boundary_residue_value
#print axioms KT3.OrthogonalLimit.boundary_zero
#print axioms KT3.OrthogonalLimit.stokes_contradiction
