import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas

/-! # Cancelling a normal coordinate in a maximum-norm order estimate

Holding the other coordinates fixed, apply the maximum principle in
the chosen coordinate. The maximum norm is exactly the circle radius
on the boundary, including when some other coordinates vanish.
-/
open Filter Metric Asymptotics
open scoped Topology
namespace KT3.Jet
noncomputable section
variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype ι] [DecidableEq ι] {x : E} {b : E × (ι → ℂ) → ℂ}

theorem coord_circle (i : ι) {d : ℕ} {r C : ℝ} (hr : 0 < r) {w : ι → ℂ}
    (hw : ‖w‖ ≤ r) (hb : ∀ v, ‖v‖ ≤ r → AnalyticAt ℂ b (x,v))
    (ho : ∀ v : ι → ℂ, ‖v‖ = r → ‖v i * b (x,v)‖ ≤ C * r ^ (d+1)) :
    ‖b (x,w)‖ ≤ C * r ^ d := by
  let u : ℂ → (ι → ℂ) := Function.update w i
  have hnorm (t : ℂ) (ht : ‖t‖ ≤ r) : ‖u t‖ ≤ r := by
    apply (pi_norm_le_iff_of_nonneg hr.le).mpr
    intro j
    by_cases e : j = i
    · simpa only [u,e,Function.update_self] using ht
    simp only [u,Function.update_of_ne e]
    exact (norm_le_pi_norm w j).trans hw
  have ha : AnalyticOnNhd ℂ (fun t => b (x,u t)) (closedBall 0 r) := by
    intro t ht
    have hu : AnalyticAt ℂ u t := by
      apply (analyticAt_pi_iff (f := fun j t => u t j)).mpr
      intro j
      by_cases e : j = i
      · simp only [u,e,Function.update_self]
        exact analyticAt_id
      simp only [u,Function.update_of_ne e]
      exact analyticAt_const
    exact (hb _ (hnorm t (mem_closedBall_zero_iff.mp ht))).comp
      (f := fun z => (x,u z)) (analyticAt_const.prod hu)
  have he : (fun t => b (x,u t)) (w i) = b (x,w) := by simp [u]
  rw [← he]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (ha.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl
  · intro t ht
    have ht' := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere ht)
    have heq : ‖u t‖ = r := (hnorm t ht'.le).antisymm (by
      simpa only [u,Function.update_self,ht'] using norm_le_pi_norm (u t) i)
    have h := ho _ heq
    have hi : u t i = t := Function.update_self i t w
    rw [hi,norm_mul,ht',pow_succ,← mul_assoc,mul_comm r] at h
    exact le_of_mul_le_mul_right h hr
  · rw [closure_ball _ hr.ne']
    exact mem_closedBall_zero_iff.mpr ((norm_le_pi_norm _ _).trans hw)

theorem coord_bound (hb : AnalyticAt ℂ b (x,0)) (i : ι) {d : ℕ}
    (ho : (fun q : E × (ι → ℂ) => q.2 i * b q) =O[𝓝 (x,0)] (fun q => ‖q.2‖ ^ (d+1))) :
    b =O[𝓝 (x,0)] (fun q => ‖q.2‖ ^ d) := by
  obtain ⟨C,hC⟩ := ho.bound
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hb.eventually_analyticAt.and hC)
  refine IsBigO.of_bound C ?_
  filter_upwards [ball_mem_nhds (x,(0 : ι → ℂ)) hε] with q hq
  rw [mem_ball,Prod.dist_eq,dist_zero_right,max_lt_iff] at hq
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  have t : Tendsto (fun r : ℝ => C * r^d) (𝓝[>] ‖q.2‖) (𝓝 (C * ‖q.2‖^d)) :=
    (continuous_const.mul (continuous_id.pow d)).continuousWithinAt
  apply ge_of_tendsto t
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hq.2)] with r hr hδ
  have hlt : ‖q.2‖ < r := hr
  have h (v : ι → ℂ) (hv : ‖v‖ ≤ r) : (q.1,v) ∈ ball (x,0) ε := by
    rw [mem_ball,Prod.dist_eq,dist_zero_right]
    exact max_lt hq.1 (hv.trans_lt hδ)
  apply coord_circle i ((norm_nonneg _).trans_lt hlt) hlt.le (fun v hv => (he (h v hv)).1)
  intro v hv
  have e : ‖v i * b (q.1,v)‖ ≤ C * ‖‖v‖ ^ (d+1)‖ := (he (h v hv.le)).2
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),hv] at e
  exact e

end
end KT3.Jet
#print axioms KT3.Jet.coord_circle
#print axioms KT3.Jet.coord_bound
