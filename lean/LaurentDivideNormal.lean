import LaurentDivide
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.Ring

/-! # Normal Taylor coefficients of a meromorphic section

Iterate holomorphic division in the normal variable. At each step the
restriction to the zero section gives a holomorphic coefficient. This
constructs both a finite Laurent polynomial and its positive-order tail.
-/
open Filter Asymptotics
open scoped Topology Classical
noncomputable section
namespace KT3.LaurentDivide

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E × ℂ → ℂ} {p : E}

def shift (f : E × ℂ → ℂ) : E × ℂ → ℂ :=
  quotient (fun z => f z - f (z.1,0)) Prod.snd

omit [NormedSpace ℂ E] in
theorem shift_eq (f : E × ℂ → ℂ) (z : E × ℂ) :
    f z = f (z.1,0) + z.2 * shift f z := by
  by_cases hn : z.2 = 0
  · rcases z with ⟨z,t⟩
    change t = 0 at hn
    simp [hn]
  rw [add_comm,← sub_eq_iff_eq_add]
  exact eq (w := Prod.snd) (f := fun y => f y - f (y.1,0)) hn

variable [FiniteDimensional ℂ E]

theorem analytic_shift (hf : AnalyticAt ℂ f (p,0)) :
    AnalyticAt ℂ (shift f) (p,0) := by
  have hg : AnalyticAt ℂ (fun z : E × ℂ => f z - f (z.1,0)) (p,0) :=
    hf.sub (hf.comp_of_eq (analyticAt_fst.prod analyticAt_const) rfl)
  apply analyticAt analyticAt_snd (hg.eventually_analyticAt.mono fun _ h _ => h)
  intro _
  obtain ⟨K,S,hS,hK⟩ := (hf.contDiffAt (n := 1)).exists_lipschitzOnWith
  have ht : Tendsto (fun z : E × ℂ => (z.1,(0:ℂ))) (𝓝 (p,0)) (𝓝 (p,0)) :=
    (continuous_fst.prodMk continuous_const).continuousAt
  refine IsBigO.of_bound K ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds hS,
    mem_nhdsWithin_of_mem_nhds (ht hS)] with z hz hz'
  have h := hK.dist_le_mul z hz (z.1,0) hz'
  rw [dist_eq_norm,Prod.dist_eq,dist_self,dist_zero_right,max_eq_right (norm_nonneg _)] at h
  exact h

theorem analytic_iterate (hf : AnalyticAt ℂ f (p,0)) (n : ℕ) :
    AnalyticAt ℂ (shift^[n] f) (p,0) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact analytic_shift ih

/-- Inverse powers indexed from zero. The coefficient with index zero is
the constant term of the original meromorphic section. -/
def coeff (ν : ℕ) (f : E × ℂ → ℂ) (l : ℕ) (z : E) := (shift^[ν-l] f) (z,0)

theorem analytic_coeff (hf : AnalyticAt ℂ f (p,0)) (ν l : ℕ) :
    AnalyticAt ℂ (coeff ν f l) p :=
  (analytic_iterate hf (ν-l)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl

omit [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
theorem expansion (ν : ℕ) (f : E × ℂ → ℂ) (z : E) {t : ℂ} (ht : t ≠ 0) :
    f (z,t) * t⁻¹ ^ ν = (∑ l ∈ Finset.range (ν+1), coeff ν f l z * t⁻¹ ^ l) +
      t * (shift^[ν+1] f) (z,t) := by
  induction ν generalizing f with
  | zero =>
    simpa [coeff] using shift_eq f (z,t)
  | succ ν ih =>
    have hs : (∑ l ∈ Finset.range (ν+1), coeff (ν+1) f l z * t⁻¹ ^ l) =
        ∑ l ∈ Finset.range (ν+1), coeff ν (shift f) l z * t⁻¹ ^ l := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [coeff,coeff,Nat.succ_sub (Nat.le_of_lt_succ (Finset.mem_range.mp hl)),
        Function.iterate_succ_apply]
    rw [Finset.sum_range_succ,hs,Function.iterate_succ_apply shift (ν+1) f,
      add_right_comm,← ih,show coeff (ν+1) f (ν+1) z = f (z,0) by simp [coeff],
      shift_eq f (z,t)]
    change (f (z,0) + t * shift f (z,t)) * _ = _
    rw [add_mul,pow_succ,add_comm]
    congr 1
    calc
      _ = shift f (z,t) * t⁻¹ ^ ν * (t * t⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ ht,mul_one]

end KT3.LaurentDivide
end
#print axioms KT3.LaurentDivide.shift_eq
#print axioms KT3.LaurentDivide.analytic_shift
#print axioms KT3.LaurentDivide.analytic_iterate
#print axioms KT3.LaurentDivide.analytic_coeff
#print axioms KT3.LaurentDivide.expansion
