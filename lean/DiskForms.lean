import AngularInterval
import PolarTrace
import PolarFactor

/-! # From a moving normal disk and a smooth numerator to both boundary traces -/
namespace KT3.Normal
open ANNS.ScalarExteriorProduct Step2Flat SerreTube
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6000
set_option maxHeartbeats 850000
variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ}

structure DiskForms (C : Disc X) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) where
  vertical : X × ℂ → (ℂ →L[ℝ] E)
  h : X × ℂ → Fin (2*d) → E
  dw : X × ℂ → Form E 1
  u : X × ℂ → Form E (2*d)
  cv : Continuous vertical
  ch : Continuous h
  cd : Continuous dw
  cu : Continuous u
  normal : ∀ x z, ‖z‖ ≤ C.R → ∀ b, oneToLinear (dw (x,z)) (vertical (x,z) b) = C.D x z b
  tangent : ∀ x i, oneToLinear (dw (x,0)) (h (x,0) i) = 0

namespace DiskForms
variable {C : Disc X} (F : DiskForms C E d)

def pos (p : ℝ × X × ℝ) := (p.2.1,p.1 • dir p.2.2)

theorem pos_cont : Continuous (pos (X := X)) :=
  continuous_snd.fst.prodMk (continuous_fst.smul (continuous_dir.comp continuous_snd.snd))

def angle (p : ℝ × X × ℝ) :=
  F.vertical (pos p) (Complex.I * dir p.2.2)

theorem angle_cont : Continuous F.angle :=
  (F.cv.comp pos_cont).clm_apply (continuous_const.mul (continuous_dir.comp continuous_snd.snd))

def frame (p : ℝ × X × ℝ) := Matrix.vecCons (F.angle p) (F.h (pos p))

theorem frame_cont (i : Fin (2*d+1)) : Continuous (fun p => F.frame p i) := by
  cases i using Fin.cases with
  | zero => exact F.angle_cont
  | succ j => exact (continuous_apply j).comp (F.ch.comp pos_cont)

def patch : Patch X d where
  toDisc := C
  theta x := F.u (x,0) (F.h (x,0))
  hol _ := ⟨0,Fin.elim0,Fin.elim0⟩
  tangential p := F.u (pos p) (F.h (pos p))
  horizontal p i := oneToLinear (F.dw (pos p)) (F.h (pos p) i)
  mixed p i := (-1 : ℂ)^i.val * F.u (pos p) (i.succ.removeNth (F.frame p))
  ct := (F.cu.comp pos_cont).eval (F.ch.comp pos_cont)
  ch i := by
    simp only [oneToLinear_apply]
    exact (F.cd.comp pos_cont).eval (continuous_pi fun _ =>
      (continuous_apply i).comp (F.ch.comp pos_cont))
  cm i := continuous_const.mul ((F.cu.comp pos_cont).eval (continuous_pi fun k =>
    F.frame_cont (i.succ.succAbove k)))
  restriction x t := by simp only [Excess.vanish,sub_zero,pos,zero_smul]
  base x t i := by simp only [pos,zero_smul]; exact F.tangent x i

variable [FiniteDimensional ℝ E]

def trace {r : ℝ} (hr : 0 ≤ r) (hb : r ≤ C.R) (x : X) (t : ℝ) :
    Trace F.patch E r x t where
  a := F.angle (r,x,t)
  h := F.h (x,r • dir t)
  dw := F.dw (x,r • dir t)
  u := F.u (x,r • dir t)
  angular := F.normal _ _ ((angular_norm hr t).trans_le hb) _
  tangent := rfl
  horizontal _ := rfl
  mixed _ := rfl

end DiskForms
end
end KT3.Normal
#print axioms KT3.Normal.DiskForms.patch
#print axioms KT3.Normal.DiskForms.trace
