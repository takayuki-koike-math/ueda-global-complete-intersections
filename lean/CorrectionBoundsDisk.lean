import Convergence

/-! # Absolute domination on a common disk

The radius is chosen before the chart, base point and scalar argument.
The majorant bounds even the sum of absolute values of all corrections. -/
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KT3.Laurent
open Filter
open scoped Topology
noncomputable section
variable {J : Type} {f : J → ℕ → ℂ} {C ρ : ℝ}

def majorantValue (C ρ t : ℝ) : ℝ :=
  ∑' n : ℕ, Majorant.coeff (C/ρ) (1/ρ) n * t^n

def correctionTerm (f : J → ℕ → ℂ) (n : ℕ) (p : J × ℂ) : ℂ :=
  f p.1 (n+1) * p.2 ^ (n+2)

structure CommonDisk (f : J → ℕ → ℂ) (C ρ R : ℝ) : Prop where
  positive : 0 < R
  converges : ∀ t : ℝ, 0 ≤ t → t ≤ R →
    Summable (fun n : ℕ => Majorant.coeff (C/ρ) (1/ρ) n * t^n)
  absolute : ∀ j z, ‖z‖ ≤ R → Summable (fun n : ℕ => ‖correctionTerm f n (j,z)‖)
  domination : ∀ j z, ‖z‖ ≤ R →
    ∑' n : ℕ, ‖correctionTerm f n (j,z)‖ ≤ ‖z‖ * majorantValue C ρ ‖z‖
  uniform : TendstoUniformlyOn (fun T : Finset ℕ => fun p => ∑ n ∈ T, correctionTerm f n p)
    (fun p => ∑' n, correctionTerm f n p) atTop {p | ‖p.2‖ ≤ R}

/-- Any positive radius where the scalar majorant converges works for
every family satisfying the same uniform estimate. -/
theorem UniformEstimate.on_disk
    (h : UniformEstimate f C ρ) (hC : 0 < C) (hρ : 0 < ρ) {R : ℝ} (hR : 0 < R)
    (hB : Summable (fun n : ℕ => Majorant.coeff (C/ρ) (1/ρ) n * R^n)) :
    CommonDisk f C ρ R := by
  let b := Majorant.coeff (C/ρ) (1/ρ)
  have hn : ∀ n, 0 ≤ b n := Majorant.coeff_nonneg (div_pos hC hρ) (div_pos zero_lt_one hρ)
  have hs (t : ℝ) (ht : 0 ≤ t) (hr : t ≤ R) : Summable (fun n => b n * t^n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hn n) (pow_nonneg ht _))
      (fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hr n) (hn n)) hB
  have hd (t : ℝ) (ht : 0 ≤ t) (hr : t ≤ R) :
      HasSum (fun n : ℕ => b (n+1) * t^(n+2)) (t * majorantValue C ρ t) := by
    have e := (hs t ht hr).tsum_eq_zero_add
    have e' : majorantValue C ρ t = ∑' n : ℕ, b (n+1) * t^(n+1) := by
      simpa only [majorantValue,b,Majorant.coeff_zero,zero_mul,zero_add] using e
    rw [e',mul_comm]
    have e'' : (fun n : ℕ => b (n+1) * t^(n+2)) =
        fun n => b (n+1) * t^(n+1) * t := by
      funext n
      rw [pow_succ t (n+1),mul_assoc]
    rw [e'']
    exact ((summable_nat_add_iff 1).mpr (hs t ht hr)).hasSum.mul_right t
  have hv (n : ℕ) (p : J × ℂ) {t : ℝ} (hp : ‖p.2‖ ≤ t) :
      ‖correctionTerm f n p‖ ≤ b (n+1) * t^(n+2) := by
    rw [correctionTerm,norm_mul,norm_pow]
    exact mul_le_mul (h.bound hC hρ _ (Nat.succ_pos n) p.1)
      (pow_le_pow_left₀ (norm_nonneg _) hp _) (pow_nonneg (norm_nonneg _) _) (hn _)
  have ha (j : J) (z : ℂ) (hz : ‖z‖ ≤ R) :
      Summable (fun n : ℕ => ‖correctionTerm f n (j,z)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hv n (j,z) le_rfl)
      (hd _ (norm_nonneg _) hz).summable
  refine ⟨hR,hs,ha,?_,?_⟩
  · intro j z hz
    have he := hd _ (norm_nonneg _) hz
    exact ((ha j z hz).tsum_le_tsum (fun n => hv n (j,z) le_rfl) he.summable).trans_eq he.tsum_eq
  · exact tendstoUniformlyOn_tsum (hd R hR.le le_rfl).summable (fun n p hp => hv n p hp)

theorem UniformEstimate.common_disk
    (h : UniformEstimate f C ρ) (hC : 0 < C) (hρ : 0 < ρ) :
    ∃ R, CommonDisk f C ρ R := by
  obtain ⟨R,hR,hB⟩ := Majorant.coeff_summable (div_pos hC hρ) (div_pos zero_lt_one hρ)
  exact ⟨R,h.on_disk hC hρ hR hB⟩

theorem CommonDisk.norm_bound {R : ℝ} (h : CommonDisk f C ρ R)
    (j : J) (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖∑' n : ℕ, f j (n+1) * z^(n+2)‖ ≤ ‖z‖ * majorantValue C ρ ‖z‖ :=
  (norm_tsum_le_tsum_norm (h.absolute j z hz)).trans (h.domination j z hz)

end
end KT3.Laurent
#print axioms KT3.Laurent.UniformEstimate.on_disk
#print axioms KT3.Laurent.UniformEstimate.common_disk
#print axioms KT3.Laurent.CommonDisk.norm_bound
