import Convergence

/-! # The first two applications of the uniform estimate

Each index ranges over a chart together with a point of its open base.
The supremum is real because the uniform estimate bounds the whole family. -/
namespace KT3.Laurent
open Filter
open scoped Topology
noncomputable section
variable {J : Type} {f : J → ℕ → ℂ} {C ρ : ℝ}

/-- The coefficient size M_m, with f j m standing for F_{j,m+1}. -/
def correctionSize (f : J → ℕ → ℂ) (m : ℕ) : ℝ :=
  sSup (Set.range (fun j => ‖f j m‖))

theorem correctionSize_le [Nonempty J] {m : ℕ} {R : ℝ}
    (h : ∀ j, ‖f j m‖ ≤ R) : correctionSize f m ≤ R := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨j,rfl⟩
  exact h j

theorem principal_two (s : ℕ → ℂ) (w : ℂ) :
    principalValue (previous s 2) 2 w = (1/2 : ℂ) * w⁻¹ ^ 2 + s 1 * w⁻¹ ∧
    known (previous s 2) 2 = -(s 1 ^ 2) / 2 := by
  have hp : previous s 2 = PowerSeries.C (s 1) * PowerSeries.X := by
    rw [previous_succ s (show 0 < 1 by decide)]
    simp [previous]
  obtain ⟨h₂,h₁,hq,_⟩ := second_order (s 1) (s 2)
  have he : Finset.Icc 1 2 = ({1,2} : Finset ℕ) := by decide
  rw [hp,principalValue,he,Finset.sum_pair (by decide : (1:ℕ) ≠ 2),h₁,h₂,pow_one,add_comm]
  exact ⟨rfl,hq⟩

namespace UniformEstimate

theorem size_bound [Nonempty J] (h : UniformEstimate f C ρ) (hC : 0 < C) (hρ : 0 < ρ)
    (m : ℕ) (hm : 1 ≤ m) : correctionSize f m ≤ Majorant.coeff (C/ρ) (1/ρ) m :=
  correctionSize_le (h.bound hC hρ m hm)

theorem le_size (h : UniformEstimate f C ρ) (hC : 0 < C) (hρ : 0 < ρ)
    (m : ℕ) (hm : 1 ≤ m) (j : J) : ‖f j m‖ ≤ correctionSize f m := by
  have hb : BddAbove (Set.range (fun j => ‖f j m‖)) := by
    refine ⟨Majorant.coeff (C/ρ) (1/ρ) m,?_⟩
    rintro _ ⟨k,rfl⟩
    exact h.bound hC hρ m hm k
  exact le_csSup hb (Set.mem_range_self j)

theorem size_first [Nonempty J] (h : UniformEstimate f C ρ) (hC : 0 < C) (hρ : 0 < ρ) :
    correctionSize f 1 ≤ C / ρ := by
  simpa only [Majorant.coeff_one] using h.size_bound hC hρ 1 le_rfl

theorem size_second [Nonempty J] (h : UniformEstimate f C ρ) (hC : 0 < C) (hρ : 0 < ρ) :
    correctionSize f 2 ≤
      C * (1 / (2 * ρ^2) + correctionSize f 1 / ρ) + correctionSize f 1 ^ 2 / 2 := by
  have hf := h.le_size hC hρ 1 le_rfl
  have hn : 0 ≤ correctionSize f 1 := (norm_nonneg _).trans (hf (Classical.arbitrary J))
  have hp (j : J) (w : ℂ) (hw : ‖w‖ = ρ) :
      ‖principalValue (previous (f j) 2) 2 w‖ ≤ 1 / (2 * ρ^2) + correctionSize f 1 / ρ := by
    rw [(principal_two (f j) w).1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul,norm_div,norm_one,norm_pow,norm_inv,hw,inv_pow]
      norm_num
      exact le_of_eq (by field_simp)
    · rw [norm_mul,norm_inv,hw,← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (hf j) hρ.le
  apply correctionSize_le
  intro j
  have ht := h 2 (by decide) _ (by positivity) hp j
  have hq : ‖known (previous (f j) 2) 2‖ ≤ correctionSize f 1 ^ 2 / 2 := by
    rw [(principal_two (f j) 0).2,norm_div,norm_neg,norm_pow]
    norm_num
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf j) _) zero_le_two
  let q := known (previous (f j) 2) 2
  exact (show ‖f j 2‖ = ‖f j 2 + q - q‖ by rw [add_sub_cancel_right]).le.trans
    ((norm_sub_le _ _).trans (add_le_add ht hq))

end UniformEstimate

end
end KT3.Laurent
#print axioms KT3.Laurent.principal_two
#print axioms KT3.Laurent.UniformEstimate.size_bound
#print axioms KT3.Laurent.UniformEstimate.le_size
#print axioms KT3.Laurent.UniformEstimate.size_first
#print axioms KT3.Laurent.UniformEstimate.size_second
