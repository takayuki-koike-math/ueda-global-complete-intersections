import DPKahlerPanel
import ANNS.ChapterIII.LogNormBranch
import ANNS.ChapterIII.OhsawaSemipositiveMetric

/-! # A smooth local correction near the exceptional locus and its punctured model -/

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


theorem panel_sq (i : Fin (n+1)) (z : H (n+1)) :
    FubiniStudy.sq (panel i z) =
      ‖z (Fin.last n)‖ ^ 2 * FubiniStudy.radial 1 (Slice.first n 1 z) := by
  rw [FubiniStudy.sq,Fin.sum_univ_succAbove _ i,pivot_eq,
    FubiniStudy.radial,one_mul,mul_add,mul_one,FubiniStudy.sq,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [other_eq,norm_mul,mul_pow]
  rfl

def pole (a : ℝ) (w : H (n+1)) : ℝ :=
  Real.log (FubiniStudy.sq w) - upperLog kernel a (FubiniStudy.sq w)

def adjust (i : Fin (n+1)) (a : ℝ) (z : H (n+1)) : ℝ :=
  directionWeight z - upperLog kernel a (FubiniStudy.sq (panel i z))

theorem smooth_adjust (i : Fin (n+1)) (a : ℝ) (z : H (n+1)) :
    ContDiffAt ℝ ∞ (adjust i a) z := by
  have h₁ := (FubiniStudy.potential_smooth (n:=n) 1).contDiffAt
    ((FubiniStudy.region 1 n).isOpen.mem_nhds (show Slice.first n 1 z ∈
      FubiniStudy.region 1 n from FubiniStudy.radial_pos _))
  exact (h₁.comp z ((Slice.first n 1).contDiff.restrict_scalars ℝ).contDiffAt).sub
    ((upper_smooth kernel a).contDiffAt.comp z (FubiniStudy.smooth_sq.contDiffAt.comp z
      ((panel_good i z).contDiffAt.restrict_scalars ℝ)))

theorem pole_eq (i : Fin (n+1)) (a : ℝ) {z : H (n+1)} (h : z (Fin.last n) ≠ 0) :
    pole a (panel i z) = Real.log (‖z (Fin.last n)‖ ^ 2) + adjust i a z := by
  unfold pole adjust directionWeight FubiniStudy.potential
  rw [panel_sq,Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr h))
    (FubiniStudy.radial_pos _).ne',add_sub_assoc]

theorem pole_far {a : ℝ} (ha : 0 < a) {z : H (n+1)}
    (h : a / 2 ≤ FubiniStudy.sq z) : pole a z = 0 := by
  rw [pole,upper_far kernel ha h,sub_self]

theorem small_matrix (i : Fin (n+1)) (a : ℝ) {z : H (n+1)}
    (hz : FubiniStudy.sq (panel i z) < Real.exp (threshold a - 3)) :
    matrix (adjust i a) z = matrix directionWeight z := by
  have e : adjust i a =ᶠ[𝓝 z] fun w => 1 * directionWeight w + -threshold a := by
    have hc : ContinuousAt (FubiniStudy.sq ∘ panel i) z :=
      FubiniStudy.smooth_sq.continuous.continuousAt.comp (panel_good i z).continuousAt
    filter_upwards [hc.eventually (gt_mem_nhds hz)] with w hw
    rw [Function.comp_apply] at hw
    rw [adjust,upper_small kernel a hw,one_mul,sub_eq_add_neg]
  have h₁ : ContDiffOn ℝ ∞ directionWeight ((⊤ : Opens (H (n+1))) : Set (H (n+1))) := by
    intro w _
    have h₂ := (FubiniStudy.potential_smooth (n:=n) 1).contDiffAt
      ((FubiniStudy.region 1 n).isOpen.mem_nhds (show Slice.first n 1 w ∈
        FubiniStudy.region 1 n from FubiniStudy.radial_pos _))
    exact (h₂.comp w ((Slice.first n 1).contDiff.restrict_scalars ℝ).contDiffAt).contDiffWithinAt
  refine (FubiniStudy.hessian_congr (e.fun_comp (fun t : ℝ => (t:ℂ)))).trans ?_
  have hm := FubiniStudy.hessian_affine_of_smooth (U:=⊤) h₁ 1 (-threshold a) (x:=z) trivial
  rw [Complex.ofReal_one,one_smul] at hm
  exact hm

end Kahler
end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.Kahler.panel_sq
#print axioms KT3.CI.DP.Blow.Kahler.smooth_adjust
#print axioms KT3.CI.DP.Blow.Kahler.pole_eq
#print axioms KT3.CI.DP.Blow.Kahler.pole_far
#print axioms KT3.CI.DP.Blow.Kahler.small_matrix
