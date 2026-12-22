import DPKahlerCutoff

/-! # The correction agrees with the punctured downstairs metric -/

open TopologicalSpace Filter
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open PointBlowup
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7700
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Blow
noncomputable section
variable {n : ℕ}
open OneOne Jacobian NormalCoordinates Matrix
open scoped Matrix ComplexOrder ContDiff
namespace Kahler
open Plurisubharmonic Plurisubharmonic.Strict
open AnalyticGeometry.Exhaustion
open Ohsawa (kernel)

open Pluriharmonic Pluriharmonic.Punctured

theorem log_norm_sq {f : H n → ℂ} {z : H n} (hf : AnalyticAt ℂ f z)
    (hn : f z ≠ 0) :
    matrix (fun w => Real.log (‖f w‖ ^ 2)) z = 0 := by
  have hh := holomorphic ((branch_analytic (x:=f z) hn).comp hf)
  apply (at_iff.mp ((hh.add hh.conjugate).congr (g:=Hypersurface.lift
    (fun w => Real.log (‖f w‖ ^ 2))) ?_)).2
  filter_upwards [hf.continuousAt.eventually_ne hn] with y hy
  change branch (f z) (f y) + _ = (Real.log (‖f y‖ ^ 2) : ℂ)
  rw [Real.log_pow,branch_real (x:=f z) (z:=f y) hn hy]
  simp [Complex.add_conj,Function.comp_apply]

theorem pole_smooth (a : ℝ) {z : H (n+1)} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (pole a) z :=
  (FubiniStudy.smooth_sq.contDiffAt.log (FubiniStudy.sq_pos hz).ne').sub
    ((upper_smooth kernel a).contDiffAt.comp z FubiniStudy.smooth_sq.contDiffAt)

theorem panel_ne (i : Fin (n+1)) {z : H (n+1)} (h : z (Fin.last n) ≠ 0) :
    panel i z ≠ 0 := fun e => h ((pivot_eq i z).symm.trans (congrFun e i))

theorem adjust_pull (i : Fin (n+1)) (a : ℝ) {z : H (n+1)} (h : z (Fin.last n) ≠ 0) :
    matrix (adjust i a) z = pull (matrix (pole a) (panel i z)) (hol (panel i) z) := by
  let f : H (n+1) →L[ℂ] ℂ := ContinuousLinearMap.proj (Fin.last n)
  let l (v : H (n+1)) := Real.log (‖f v‖ ^ 2)
  have hl : ContDiffAt ℝ 2 l z :=
    ((f.analyticAt z).contDiffAt.restrict_scalars ℝ).norm_sq ℂ |>.log
      (pow_ne_zero _ (norm_ne_zero_iff.mpr h))
  have e : pole a ∘ panel i =ᶠ[𝓝 z] l + adjust i a :=
    (f.continuous.continuousAt.eventually_ne h).mono (fun _ hw => pole_eq i a hw)
  have t : matrix (pole a ∘ panel i) z = matrix (l + adjust i a) z :=
    FubiniStudy.hessian_congr (e.fun_comp (fun x : ℝ => (x:ℂ)))
  have he : matrix l z = 0 := log_norm_sq (f.analyticAt _) h
  rw [matrix_add hl ((smooth_adjust i a z).of_le (by simp)),he,zero_add] at t
  refine t.symm.trans ?_
  exact Levi.formula_127 (g:=Hypersurface.lift (pole a))
    (Hypersurface.smooth_lift ((pole_smooth a (panel_ne i h)).of_le (by simp))) (panel_good i z)

theorem zero_pole {a : ℝ} (ha : 0 < a) {z : H (n+1)}
    (hz : a/2 < FubiniStudy.sq z) : matrix (pole a) z = 0 := by
  have e : pole a =ᶠ[𝓝 z] fun _ => 0 :=
    (FubiniStudy.smooth_sq.continuous.continuousAt.eventually (lt_mem_nhds hz)).mono
      (fun _ hw => pole_far ha hw.le)
  refine (FubiniStudy.hessian_congr (e.fun_comp (fun t : ℝ => (t:ℂ)))).trans ?_
  exact (at_iff.mp (holomorphic analyticAt_const)).2

end Kahler
end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.Kahler.log_norm_sq
#print axioms KT3.CI.DP.Blow.Kahler.pole_smooth
#print axioms KT3.CI.DP.Blow.Kahler.adjust_pull
#print axioms KT3.CI.DP.Blow.Kahler.zero_pole
