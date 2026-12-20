import PowerBound
import Oka.Family

/-!
# Analytic solution germs from the coefficient estimate

Use the finite-dimensional Cauchy theorem for complex differentiable
functions in Oka.Family. The solution theorem in the singular-curve
library has an eventual ContDiffAt conclusion.
-/
namespace KT3.Laurent
open Filter Asymptotics
open scoped Topology ContDiff
noncomputable section

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure Solution (p : E) (idx : E → J) (f : J → ℕ → ℂ) (w u : E → ℂ) : Prop where
  analytic : AnalyticAt ℂ u p
  zero : u p = 0
  first : HasFDerivAt u (fderiv ℂ w p) p
  equation : ∀ᶠ x in 𝓝 p, u x + (∑' n : ℕ, f (idx x) (n+1) * (u x)^(n+2)) = w x
  divisor : ∀ᶠ x in 𝓝 p, u x = 0 ↔ w x = 0

/-- For all degrees there is one fixed base chart on which the
coefficients are holomorphic. No joint convergence assumption. -/
def RegularFamily (p : E) (idx : E → J) (f : J → ℕ → ℂ) : Prop :=
  ∃ U : Set E, IsOpen U ∧ p ∈ U ∧
    ∀ n : ℕ, AnalyticOnNhd ℂ (fun x => f (idx x) (n+1)) U

variable {f : J → ℕ → ℂ} {D : ChartPair E J} {C ρ : ℝ}

theorem ChartPair.right_coordinate (D : ChartPair E J) :
    AnalyticAt ℂ D.wk D.p ∧ D.wk D.p = 0 := by
  obtain ⟨L,hl,_,he⟩ := D.ratio
  exact ⟨(D.hw.mul hl).congr (he.mono fun _ h => h.symm),
    by rw [he.self_of_nhds, D.hw0, zero_mul]⟩

theorem ChartPair.Stage.approximation {m : ℕ} (h : D.Stage f m) :
    ∃ u v : E → ℂ,
      FiniteInverse D.p (m+1) (fun x => f (D.left x)) D.w u ∧
      FiniteInverse D.p (m+1) (fun x => f (D.right x)) D.wk v ∧
      (fun x => D.t * v x - u x) =O[𝓝 D.p] (fun x => ‖x-D.p‖^(m+2)) := by
  obtain ⟨u,v,e,hj,hk,he,hflat⟩ := h
  refine ⟨u,v,hj,hk,?_⟩
  have hw : D.w =O[𝓝 D.p] (fun x => ‖x-D.p‖) := by
    simpa only [D.hw0,sub_zero] using D.hw.differentiableAt.isBigO_sub.norm_right
  have hb := (hw.pow (m+2)).mul (he.continuousAt.tendsto.isBigO_one ℝ)
  exact hb.congr' (hflat.mono fun _ h => h.symm) (Eventually.of_forall fun _ => mul_one _)

variable [FiniteDimensional ℂ E]

theorem analytic_of_smooth_germ {p : E} {u : E → ℂ}
    (hu : ∀ᶠ x in 𝓝 p, ContDiffAt ℂ ∞ u x) : AnalyticAt ℂ u p := by
  obtain ⟨U,hs,ho,hp⟩ := mem_nhds_iff.mp hu
  have hd : DifferentiableOn ℂ u U := fun x hx =>
    ((show ContDiffAt ℂ ∞ u x from hs hx).differentiableAt (by simp)).differentiableWithinAt
  exact Oka.Cauchy.analyticOnNhd_of_differentiableOn ho hd p hp

theorem UniformEstimate.solution (h : UniformEstimate f C ρ) (hC : 0 < C) (hρ : 0 < ρ)
    {p : E} {idx : E → J} {w : E → ℂ} (hw : AnalyticAt ℂ w p) (h0 : w p = 0)
    (hr : RegularFamily p idx f) :
    ∃ u : E → ℂ, Solution p idx f w u := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨U,ho,hp,hf⟩ := hr
  obtain ⟨V,hs,hv,hpv⟩ := mem_nhds_iff.mp hw.eventually_analyticAt
  have hd : AnalyticOnNhd ℂ w (U ∩ V) := fun _ hx => hs hx.2
  have he := ho.inter hv
  obtain ⟨u,hu,hz,hdu,heq,hdiv,_⟩ :=
    h.scalar_inverse hC hρ w p idx (U ∩ V) he ⟨hp,hpv⟩
      (hd.contDiffOn he.uniqueDiffOn) h0
      (fun n => ((hf n).mono Set.inter_subset_left).contDiffOn he.uniqueDiffOn)
  exact ⟨u,analytic_of_smooth_germ hu,hz,hdu,heq,hdiv⟩

end
end KT3.Laurent

#print axioms KT3.Laurent.ChartPair.right_coordinate
#print axioms KT3.Laurent.ChartPair.Stage.approximation
#print axioms KT3.Laurent.analytic_of_smooth_germ
#print axioms KT3.Laurent.UniformEstimate.solution
