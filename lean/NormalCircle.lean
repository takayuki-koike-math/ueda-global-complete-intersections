import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Angular factor of a logarithmic pole on a normal disc

Work in a local trivialization of the normal bundle. Only the derivative at
the centre is complex linear. The coordinate on the disc may be smooth and
non-holomorphic away from the centre.
-/
namespace KT3.Normal
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

def dir (t : ℝ) := Complex.exp ((t : ℂ) * Complex.I)

theorem dir_ne (t : ℝ) : dir t ≠ 0 := Complex.exp_ne_zero _

theorem dir_deriv (t : ℝ) : HasDerivAt dir (Complex.I * dir t) t := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
  unfold dir
  simpa [mul_comm] using! h

theorem continuous_dir : Continuous dir := continuous_iff_continuousAt.2
  fun t => (dir_deriv t).continuousAt

variable {X : Type} [TopologicalSpace X]

structure Disc (X : Type) [TopologicalSpace X] where
  w : X → ℂ → ℂ
  D : X → ℂ → (ℂ →L[ℝ] ℂ)
  zero : ∀ x, w x 0 = 0
  deriv : ∀ x z, HasFDerivAt (w x) (D x z) z
  cont : Continuous (Function.uncurry D)
  first : X → ℂ
  transverse : ∀ x, first x ≠ 0
  linear : ∀ x z, D x 0 z = first x * z
  R : ℝ
  pos : 0 < R
  simple : ∀ x z, z ≠ 0 → ‖z‖ ≤ R → w x z ≠ 0

namespace Disc
variable (C : Disc X)

/-- The real radial mean makes division by r continuous at the zero section. -/
def mean (x : X) (z u : ℂ) := ∫ s : ℝ in Icc 0 1, C.D x (s • z) u

theorem mean_zero (x : X) (u : ℂ) : C.mean x 0 u = C.first x * u := by
  simp [mean, C.linear, measureReal_def, Real.volume_Icc]

theorem along (x : X) (r t : ℝ) :
    HasDerivAt (fun θ => C.w x (r • dir θ))
      (r • C.D x (r • dir t) (Complex.I * dir t)) t := by
  have h := (C.deriv x _).comp_hasDerivAt t ((dir_deriv t).const_smul r)
  simpa only [map_smul, Function.comp_def, Pi.smul_apply] using! h

theorem radial (x : X) (r : ℝ) (u : ℂ) :
    C.w x (r • u) = r • C.mean x (r • u) u := by
  let z := r • u
  have h (s : ℝ) : HasDerivAt (fun t : ℝ => C.w x (t • z)) (C.D x (s • z) z) s := by
    simpa only [one_smul, Function.comp_def] using
      (C.deriv x _).comp_hasDerivAt s ((hasDerivAt_id' s).smul_const z)
  have hc : Continuous fun s : ℝ => C.D x (s • z) z :=
    (C.cont.comp (continuous_const.prodMk (continuous_id.smul continuous_const))).clm_apply
      continuous_const
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => h s) (hc.intervalIntegrable _ _)
  rw [one_smul,zero_smul,C.zero,sub_zero,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc] at he
  change C.w x z = _
  rw [← he,mean,← integral_smul]
  simp only [z,map_smul]

theorem mean_ne (x : X) {r : ℝ} (hr : 0 ≤ r) (hR : r ≤ C.R) (t : ℝ) :
    C.mean x (r • dir t) (dir t) ≠ 0 := by
  rcases hr.eq_or_lt with hr | hr
  · rw [← hr,zero_smul,mean_zero]
    exact mul_ne_zero (C.transverse _) (dir_ne _)
  intro h
  have hw := C.simple x (r • dir t) (smul_ne_zero hr.ne' (dir_ne _)) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,dir,Complex.norm_exp]
    simpa using hR)
  rw [C.radial,h,smul_zero] at hw
  exact hw rfl

theorem continuous_mean [LocallyCompactSpace X] [FirstCountableTopology X] :
    Continuous fun p : X × ℂ × ℂ => C.mean p.1 p.2.1 p.2.2 := by
  apply continuous_parametric_integral_of_continuous (s := Icc 0 1) _ isCompact_Icc
  exact (C.cont.comp ((continuous_fst.fst).prodMk
    (continuous_snd.smul continuous_fst.snd.fst))).clm_apply continuous_fst.snd.snd

end Disc
end
end KT3.Normal

#print axioms KT3.Normal.dir_deriv
#print axioms KT3.Normal.Disc.along
#print axioms KT3.Normal.Disc.radial
#print axioms KT3.Normal.Disc.mean_ne
#print axioms KT3.Normal.Disc.continuous_mean
