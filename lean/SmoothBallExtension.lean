module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Extending a family of maps from an open ball while preserving its derivatives -/

@[expose] public section
open Set Function Filter
open scoped Topology ContDiff

namespace ANNS.SmoothBall
variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {r R : ℝ}

/-- A smooth map with range in an open ball and germ equal to the identity
at every point of a prescribed smaller closed ball. -/
theorem exists_cutoff (hr : 0 < r) (hlt : r < R) :
    ∃ f : E → E, ContDiff ℝ ∞ f ∧ (∀ z, ‖f z‖ < R) ∧
      ∀ z, ‖z‖ ≤ r → f =ᶠ[𝓝 z] id := by
  let b : ContDiffBump (0 : E) := ⟨(r + R) / 2,R,by linarith,by linarith⟩
  refine ⟨fun z => b z • z,b.contDiff.smul contDiff_id,?_,?_⟩
  · intro z
    change ‖b z • z‖ < R
    by_cases h : ‖z‖ < R
    · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg b.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg z) b.le_one).trans_lt h
    · have hz : b z = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_not_gt h)
      rw [hz,zero_smul,norm_zero]
      exact hr.trans hlt
  · intro z hz
    have h : z ∈ Metric.ball (0 : E) b.rIn := by
      rw [mem_ball_zero_iff]
      change ‖z‖ < (r + R) / 2
      linarith
    filter_upwards [b.eventuallyEq_one_of_mem_ball h] with u hu
    change b u = 1 at hu
    rw [hu,one_smul,id]

/-- Extension of a separately differentiable family with jointly continuous
vertical derivative. No regularity of the parameter space beyond a topology is used. -/
theorem exists_extension {X : Type*} [TopologicalSpace X] (hr : 0 < r) (hlt : r < R)
    (w : X → E → G) (D : X → E → (E →L[ℝ] G))
    (hd : ∀ x z, ‖z‖ < R → HasFDerivAt (w x) (D x z) z)
    (hc : ContinuousOn (uncurry D) (univ ×ˢ Metric.ball (0 : E) R)) :
    ∃ (v : X → E → G) (A : X → E → (E →L[ℝ] G)),
      (∀ x z, HasFDerivAt (v x) (A x z) z) ∧ Continuous (uncurry A) ∧
      ∀ x z, ‖z‖ ≤ r → v x z = w x z ∧ A x z = D x z := by
  obtain ⟨f,hf,hrange,hid⟩ := exists_cutoff (E:=E) hr hlt
  let v := fun x => w x ∘ f
  let A := fun x z => (D x (f z)).comp (fderiv ℝ f z)
  have ha : ∀ x z, HasFDerivAt (v x) (A x z) z :=
    fun x z => (hd x _ (hrange z)).comp z ((hf.differentiable (by simp)) z).hasFDerivAt
  refine ⟨v,A,ha,?_,?_⟩
  · have hu : Continuous (fun p : X × E => D p.1 (f p.2)) :=
      hc.comp_continuous (continuous_fst.prodMk (hf.continuous.comp continuous_snd))
        (fun q => ⟨mem_univ _,mem_ball_zero_iff.mpr (hrange q.2)⟩)
    exact hu.clm_comp ((hf.continuous_fderiv (by simp)).comp continuous_snd)
  · intro x z hz
    have he : v x =ᶠ[𝓝 z] w x := (hid z hz).fun_comp (w x)
    exact ⟨he.eq_of_nhds,(ha x z).unique ((hd x z (hz.trans_lt hlt)).congr_of_eventuallyEq he)⟩

end ANNS.SmoothBall
#print axioms ANNS.SmoothBall.exists_cutoff
#print axioms ANNS.SmoothBall.exists_extension