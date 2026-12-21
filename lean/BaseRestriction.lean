import TubeFrame
import ANNS.ChapterI.SmoothFormPullback

/-! # Comparing a parallel frame with its restriction to a connected slice -/
namespace KT3.TubeFrame
open Filter Topology Set Step2Flat ANNS.FormPullback
open scoped ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} {V : Set F} {α β : E → Form E 1}
    (T : TubeFrame U α β)

theorem agree_along (hu : IsOpen U) (hv : IsOpen V) (hc : IsPreconnected V)
    {f : F → E} (hf : ContDiffOn ℝ ∞ f V) (hm : MapsTo f V U)
    {g : F → ℂ} (hg : ContDiffOn ℝ ∞ g V)
    (hd : ∀ z ∈ V, dc g z = pullback f (β - α) z)
    {c : ℂ} {x y : F} (hx : x ∈ V) (hy : y ∈ V)
    (he : T.ε (f x) = c * Complex.exp (g x)) :
    T.ε (f y) = c * Complex.exp (g y) := by
  have hs := T.smooth_log.comp hf hm
  have h : EqOn (fderiv ℝ (T.logFrame ∘ f - g)) 0 V := by
    intro z hz
    have hz' := hv.mem_nhds hz
    have e : dc (T.logFrame ∘ f) z = dc g z := by
      rw [dc_pull ((hf.contDiffAt hz').differentiableAt (by simp))
        ((T.smooth_log.contDiffAt (hu.mem_nhds (hm hz))).differentiableAt (by simp)),
        T.dlog hu (hm hz),hd z hz]
      rfl
    exact (((hs.contDiffAt hz').differentiableAt (by simp)).hasFDerivAt.sub
      ((hg.contDiffAt hz').differentiableAt (by simp)).hasFDerivAt).fderiv.trans
        (sub_eq_zero.mpr (by rw [← dc_linear, ← dc_linear g,e]))
  have hk := hv.is_const_of_fderiv_eq_zero hc
    ((hs.sub hg).differentiableOn (by simp)) h hy hx
  have e : T.logFrame (f y) + g x = T.logFrame (f x) + g y :=
    sub_eq_sub_iff_add_eq_add.mp hk
  apply mul_right_cancel₀ (Complex.exp_ne_zero (g x))
  calc
    _ = T.ε (f x) * Complex.exp (g y) := by
      rw [ε,ε,mul_assoc,← Complex.exp_add,e,Complex.exp_add,mul_assoc]
    _ = _ := by rw [he,mul_assoc,mul_comm (Complex.exp (g x)),mul_assoc]

end
end KT3.TubeFrame
#print axioms KT3.TubeFrame.agree_along
