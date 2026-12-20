import CoeffNorm
import RealMajorant
import Inverse

/-!
# Convergence from a uniform constant-term estimate

The index j may encode a chart and a base point. The number f j m is
the coefficient of degree m+1 in the inverse transformation. The estimate
on the corrected constant terms is the input from the geometry.
-/

namespace KT3.Laurent
open Filter
open scoped Topology ContDiff
noncomputable section

/-- The entire principal part evaluated on the reference circle. -/
def principalValue (A : PowerSeries ℂ) (m : ℕ) (w : ℂ) : ℂ :=
  ∑ l ∈ Finset.Icc 1 m, principalCoeff A m l * w⁻¹ ^ l

variable {J : Type}

/-- The same radius and constant work at every stage. At a given stage,
a single bound on all principal parts controls all corrected constants. -/
def UniformEstimate (f : J → ℕ → ℂ) (C ρ : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ M : ℝ, 0 ≤ M →
    (∀ j w, ‖w‖ = ρ → ‖principalValue (previous (f j) m) m w‖ ≤ M) →
    ∀ j, ‖f j m + known (previous (f j) m) m‖ ≤ C*M

variable {f : J → ℕ → ℂ} {C ρ : ℝ}

namespace UniformEstimate

/-- Simultaneous induction over the entire family. The input to the
geometric estimate is a polynomial in w⁻¹, without evaluating the local
inverse itself on the circle. -/
theorem bound (h : UniformEstimate f C ρ) (hC : 0 < C) (hρ : 0 < ρ)
    (m : ℕ) (hm : 1 ≤ m) (j : J) : ‖f j m‖ ≤ Majorant.coeff (C/ρ) (1/ρ) m := by
  have hd : 0 < ρ⁻¹ := inv_pos.mpr hρ
  let B : PowerSeries ℝ := PowerSeries.mk (Majorant.coeff (C * ρ⁻¹) ρ⁻¹)
  rw [div_eq_mul_inv,one_div]
  change ‖f j m‖ ≤ Majorant.coeff (C * ρ⁻¹) ρ⁻¹ m
  induction m using Nat.strong_induction_on generalizing j with
  | ind m ih =>
    have hA (i : J) (n : ℕ) :
        ‖PowerSeries.coeff n (previous (f i) m)‖ ≤ PowerSeries.coeff n B := by
      simp only [coeff_previous,B,PowerSeries.coeff_mk]
      split
      · next e => exact ih n e.2 e.1 i
      · rw [norm_zero]
        exact Majorant.coeff_nonneg (mul_pos hC hd) hd n
    let M := ∑ l ∈ Finset.Icc 1 m, ρ⁻¹ ^ l * PowerSeries.coeff (m-l) ((1+B)^l)
    have hp (i : J) (w : ℂ) (hw : ‖w‖ = ρ) :
        ‖principalValue (previous (f i) m) m w‖ ≤ M :=
      norm_principal_circle_le (hA i) m hw
    have hm₀ : 0 ≤ M := (norm_nonneg _).trans
      (hp j ρ (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ]))
    have hc := h m hm M hm₀ hp j
    let q := known (previous (f j) m) m
    calc
      ‖f j m‖ = ‖f j m + q - q‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖f j m + q‖ + ‖q‖ := norm_sub_le _ _
      _ ≤ C*M + ∑ k ∈ Finset.Icc 2 m, PowerSeries.coeff m (B^k) :=
        add_le_add hc (norm_known_le (hA j) m)
      _ ≤ PowerSeries.coeff m B := Majorant.laurent_majorant hC hd hm
      _ = _ := PowerSeries.coeff_mk _ _

theorem exponential_bound (h : UniformEstimate f C ρ) (hC : 0 < C) (hρ : 0 < ρ) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧ ∀ (m : ℕ), 1 ≤ m → ∀ j, ‖f j m‖ ≤ A * D^m := by
  obtain ⟨A,D,hA,hD,hb⟩ := Majorant.coeff_exp_bound (div_pos hC hρ) (div_pos zero_lt_one hρ)
  exact ⟨A,D,hA,hD,fun m hm j => (h.bound hC hρ m hm j).trans (hb m)⟩

/-- The same positive radius works for the entire family, with absolute
convergence and uniform convergence on the closed disk. -/
theorem uniform_radius (h : UniformEstimate f C ρ) (hC : 0 < C) (hρ : 0 < ρ) :
    let v (n : ℕ) (p : J × ℂ) := f p.1 (n+1) * p.2^(n+2)
    ∃ R : ℝ, 0 < R ∧
      (∀ (j : J) (z : ℂ), ‖z‖ ≤ R → Summable (fun n => ‖v n (j,z)‖)) ∧
      TendstoUniformlyOn (fun T : Finset ℕ => fun p => ∑ n ∈ T, v n p)
        (fun p => ∑' n, v n p) atTop {p | ‖p.2‖ ≤ R} := by
  intro v
  obtain ⟨R,hR,hs⟩ := Inverse.shifted_summable (div_pos hC hρ) (div_pos zero_lt_one hρ)
  have hv (n : ℕ) (p : J × ℂ) (hp : ‖p.2‖ ≤ R) :
      ‖v n p‖ ≤ Majorant.coeff (C/ρ) (1/ρ) (n+1) * R^(n+2) := by
    rw [show v n p = f p.1 (n+1) * p.2^(n+2) from rfl,norm_mul,norm_pow]
    exact mul_le_mul (h.bound hC hρ _ (Nat.succ_pos n) p.1)
      (pow_le_pow_left₀ (norm_nonneg _) hp _) (by positivity)
      (Majorant.coeff_nonneg (div_pos hC hρ) (div_pos zero_lt_one hρ) _)
  refine ⟨R,hR,fun j z hz => ?_,tendstoUniformlyOn_tsum hs hv⟩
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hv n (j,z) hz) hs

variable {P W : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

/-- For a multilinear family, it suffices for the operator norm at each
point to be bounded by one of the scalar coefficients at the same order. -/
theorem operator_inverse (h : UniformEstimate f C ρ) (hC : 0 < C) (hρ : 0 < ρ)
    (s : P → W) (a : P) (c : ∀ n, P → W [×(n + 2)]→L[ℂ] W)
    (U : Set P) (hU : IsOpen U) (ha : a ∈ U)
    (hs : ContDiffOn ℂ ∞ s U) (h0 : s a = 0)
    (hc : ∀ n, ContDiffOn ℂ ∞ (c n) U)
    (hb : ∀ n x, x ∈ U → ∃ j, ‖c n x‖ ≤ ‖f j (n+1)‖) :
    ∃ u : P → W, (∀ᶠ x in 𝓝 a, ContDiffAt ℂ ∞ u x) ∧ u a = 0 ∧
      HasFDerivAt u (fderiv ℂ s a) a ∧
      (∀ᶠ x in 𝓝 a, u x + Ueda.nonlinearSeries c (x,u x) = s x) ∧
      (∀ᶠ x in 𝓝 a, u x = 0 ↔ s x = 0) ∧
      (∀ᶠ z in 𝓝 (a,(0 : W)), z.2 + Ueda.nonlinearSeries c z = s z.1 ↔ u z.1 = z.2) := by
  apply Inverse.local_inverse hC hρ s a c U hU ha hs h0 hc
  intro n x hx
  obtain ⟨j,hj⟩ := hb n x hx
  exact hj.trans (h.bound hC hρ _ (Nat.succ_pos n) j)

/-- In codimension one, taking the actual scalar correction functions
gives a normalized local inverse with the explicit scalar series equation.
The index map selects the coefficient at the chart and base point in use. -/
theorem scalar_inverse (h : UniformEstimate f C ρ) (hC : 0 < C) (hρ : 0 < ρ)
    (s : P → ℂ) (a : P) (index : P → J)
    (U : Set P) (hU : IsOpen U) (ha : a ∈ U)
    (hs : ContDiffOn ℂ ∞ s U) (h0 : s a = 0)
    (hf : ∀ n : ℕ, ContDiffOn ℂ ∞ (fun x => f (index x) (n+1)) U) :
    ∃ u : P → ℂ, (∀ᶠ x in 𝓝 a, ContDiffAt ℂ ∞ u x) ∧ u a = 0 ∧
      HasFDerivAt u (fderiv ℂ s a) a ∧
      (∀ᶠ x in 𝓝 a, u x + (∑' n : ℕ, f (index x) (n+1) * (u x)^(n+2)) = s x) ∧
      (∀ᶠ x in 𝓝 a, u x = 0 ↔ s x = 0) ∧
      (∀ᶠ z in 𝓝 (a,(0 : ℂ)),
        z.2 + (∑' n : ℕ, f (index z.1) (n+1) * z.2^(n+2)) = s z.1 ↔ u z.1 = z.2) := by
  let c (n : ℕ) (x : P) : ℂ [×(n + 2)]→L[ℂ] ℂ :=
    f (index x) (n+1) • ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin (n+2)) ℂ
  have hc (n : ℕ) : ContDiffOn ℂ ∞ (c n) U := (hf n).smul contDiffOn_const
  have hb (n : ℕ) (x : P) (_ : x ∈ U) : ∃ j, ‖c n x‖ ≤ ‖f j (n+1)‖ := by
    refine ⟨index x,?_⟩
    simp only [c,norm_smul,ContinuousMultilinearMap.norm_mkPiAlgebra,mul_one,le_refl]
  simpa only [Ueda.nonlinearSeries,c,smul_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply,smul_eq_mul,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin] using h.operator_inverse hC hρ s a c U hU ha hs h0 hc hb

end UniformEstimate
end
end KT3.Laurent

#print axioms KT3.Laurent.UniformEstimate.bound
#print axioms KT3.Laurent.UniformEstimate.exponential_bound
#print axioms KT3.Laurent.UniformEstimate.uniform_radius
#print axioms KT3.Laurent.UniformEstimate.operator_inverse
#print axioms KT3.Laurent.UniformEstimate.scalar_inverse
