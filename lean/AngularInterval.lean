import NormalCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # Exactly one normal-circle parameter in the half-open period -/
namespace KT3.Normal
open Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 440000

theorem dir_Ico_inj : InjOn dir (Ico (0:ℝ) (2*Real.pi)) := by
  intro x hx y hy he
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have h := congrArg Complex.im hn
  simp at h
  rcases lt_trichotomy n 0 with hn'|hn'|hn'
  · have ha : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith [Real.pi_pos,hx.1,hy.2]
  · simpa [hn'] using h
  · have ha : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [Real.pi_pos,hx.2,hy.1]

theorem dir_periodic (x : ℝ) : dir (x + 2 * Real.pi) = dir x := by
  simp [dir,add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I]

theorem dir_Ico_onto {z : ℂ} :
    ∃ x ∈ Ico (0:ℝ) (2*Real.pi), ‖z‖ • dir x = z := by
  have h : ‖z‖ • dir z.arg = z := by
    rw [dir,Complex.real_smul]
    exact Complex.norm_mul_exp_arg_mul_I z
  by_cases hz : 0 ≤ z.arg
  · exact ⟨z.arg,⟨hz,by linarith [Complex.arg_le_pi z,Real.pi_pos]⟩,h⟩
  exact ⟨z.arg + 2 * Real.pi,⟨by linarith [Complex.neg_pi_lt_arg z,Real.pi_pos],by linarith⟩,
    by rw [dir_periodic,h]⟩

theorem angular_norm {t : ℝ} (ht : 0 ≤ t) (x : ℝ) : ‖t • dir x‖ = t := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  simp [dir,Complex.norm_exp]

theorem angular_inj {t : ℝ} (ht : 0 < t) :
    InjOn (fun x => t • dir x) (Ico (0:ℝ) (2*Real.pi)) :=
  fun _ hx _ hy h => dir_Ico_inj hx hy ((smul_right_injective ℂ ht.ne') h)

end
end KT3.Normal

#print axioms KT3.Normal.dir_Ico_inj
#print axioms KT3.Normal.dir_Ico_onto
#print axioms KT3.Normal.angular_inj
