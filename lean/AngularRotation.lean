import AngularInterval
import FiberRotation

/-! # Rotating a normal-circle parameter by a unitary change of frame -/

open ANNS.FiberRotation MeasureTheory
noncomputable section
namespace KT3.Normal

theorem dir_shift (a t : ℝ) : dir (shift a t) = dir t * dir a := by
  have hp : Function.Periodic dir (2*Real.pi) := dir_periodic
  have h := hp.zsmul (toIcoDiv Real.two_pi_pos 0 (t + a)) (shift a t)
  rw [shift,add_comm,toIcoDiv_zsmul_add_toIcoMod] at h
  rw [shift,← h]
  simp only [dir,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem dir_arg {z : ℂ} (hz : ‖z‖ = 1) : dir z.arg = z := by
  simpa only [hz,Complex.ofReal_one,one_mul,dir] using Complex.norm_mul_exp_arg_mul_I z

variable {Y : Type*} {g : Y → ℂ}

theorem dir_rotate (p : Y × ℝ) (hg : ‖g p.1‖ = 1) :
    dir (rotate (fun y => (g y).arg) p).2 = dir p.2 * g p.1 :=
  (dir_shift _ _).trans (congrArg (dir p.2 * ·) (dir_arg hg))

theorem arg_preserving [MeasurableSpace Y] (μ : Measure Y) (hg : Measurable g) :
    MeasurePreserving (rotate (fun y => (g y).arg))
      (μ.prod (volume.restrict period)) (μ.prod (volume.restrict period)) :=
  measurePreserving μ hg.carg

end KT3.Normal
#print axioms KT3.Normal.dir_shift
#print axioms KT3.Normal.dir_rotate
#print axioms KT3.Normal.arg_preserving
