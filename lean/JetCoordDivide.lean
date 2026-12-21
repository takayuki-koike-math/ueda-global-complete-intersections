import CorrectionDivision
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Holomorphic division of a transverse coordinate difference -/
open Filter Asymptotics
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

namespace KT3.Jet
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {ι : Type} [Fintype ι] [DecidableEq ι] {x : E}

/-- Erasing a single coordinate gives a holomorphic remainder divisible
by that coordinate, including along its zero hyperplane. -/
theorem split_coord {g : E × (ι → ℂ) → ℂ} (hg : AnalyticAt ℂ g (x,0)) (i : ι) :
    ∃ b : E × (ι → ℂ) → ℂ, AnalyticAt ℂ b (x,0) ∧
      ∀ᶠ q in 𝓝 (x,0), g q - g (q.1,Function.update q.2 i 0) = q.2 i * b q := by
  let r (q : E × (ι → ℂ)) := (q.1,Function.update q.2 i 0)
  have hw (j : ι) : AnalyticAt ℂ (fun q : E × (ι → ℂ) => q.2 j) (x,0) :=
    (analyticAt_pi_iff (f := fun j (q : E × (ι → ℂ)) => q.2 j)).mp analyticAt_snd j
  have hr : AnalyticAt ℂ r (x,0) := by
    refine analyticAt_fst.prod ?_
    apply (analyticAt_pi_iff
      (f := fun j (q : E × (ι → ℂ)) => Function.update q.2 i 0 j)).mpr
    intro j
    by_cases he : j = i
    · subst j
      simp only [Function.update_self]
      exact analyticAt_const
    · simp only [Function.update_of_ne he]
      exact hw j
  have e : r (x,0) = (x,0) := by
    refine Prod.ext rfl ?_
    funext j
    change Function.update (0 : ι → ℂ) i 0 j = 0
    by_cases hj : j = i
    · rw [hj,Function.update_self]
    · exact Function.update_of_ne hj _ _
  have hd : AnalyticAt ℂ (fun q => g q - g (r q)) (x,0) :=
    hg.sub (hg.comp_of_eq hr e)
  apply LaurentDivide.factor_of_bound hd (hw i)
  have ht : Tendsto r (𝓝 (x,0)) (𝓝 (x,0)) := by
    simpa only [e] using hr.continuousAt.tendsto
  obtain ⟨K,S,hS,hK⟩ := (hg.contDiffAt (n := 1)).exists_lipschitzOnWith
  refine IsBigO.of_bound K ?_
  filter_upwards [hS,ht hS] with q hq hs
  rw [← dist_eq_norm]
  refine (hK.dist_le_mul q hq (r q) hs).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  change dist q (q.1,Function.update q.2 i 0) ≤ ‖q.2 i‖
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  change ‖q.2 j - Function.update q.2 i 0 j‖ ≤ ‖q.2 i‖
  by_cases hji : j = i
  · rw [hji,Function.update_self,sub_zero]
  · rw [Function.update_of_ne hji,sub_self,norm_zero]
    exact norm_nonneg _

end
end KT3.Jet
#print axioms KT3.Jet.split_coord
