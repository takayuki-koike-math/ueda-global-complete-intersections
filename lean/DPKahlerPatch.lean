import DPKahlerScale
import ANNS.ChapterIII.ClosedHessianForm

/-! # Smooth closed positive metric across the full exceptional divisor -/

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

open Atlas Atlas.Pure
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {p : X}

theorem scaled_pull {m : ℕ} (M : Mat n) (P : Matrix (Fin n) (Fin m) ℂ) (t : ℝ) :
    pull (t • M) P = t • pull M P := by
  simp only [pull,transpose_smul,Matrix.mul_smul,Matrix.smul_mul]

theorem sum_pull {m : ℕ} (M N : Mat n) (P : Matrix (Fin n) (Fin m) ℂ) :
    pull (M + N) P = pull M P + pull N P := by
  simp only [pull,transpose_add,Matrix.mul_add,Matrix.add_mul]

variable (c : Center A p n) {b : A.Pure (n+1)} (g : Fundamental.Metric b)
    {a t : ℝ} (i : Fin (n+1))

def innerField (a t : ℝ) : H (n+1) → Mat (n+1) :=
  pullMetric (b.matrixIn g.val c.e) (panel i) + matrix (t • adjust i a)

theorem inner_off (a t : ℝ) {z : H (n+1)} (hn : z (Fin.last n) ≠ 0) :
    innerField c g i a t z = pullMetric (modified c g a t) (panel i) z := by
  change pull _ (hol (panel i) z) + matrix (t • adjust i a) z =
    pull (b.matrixIn g.val c.e (panel i z) + matrix (t • pole a) (panel i z)) (hol (panel i) z)
  rw [matrix_smul ((smooth_adjust i a z).of_le (by simp)),adjust_pull i a hn,
    matrix_smul ((pole_smooth a (panel_ne i hn)).of_le (by simp)),sum_pull,scaled_pull]

theorem inner_positive (ht : 0 < t) (h : Stable c g a t)
    {z : H (n+1)} (hz : panel i z ∈ c.e.target) : (innerField c g i a t z).PosDef := by
  by_cases hs : FubiniStudy.sq (panel i z) < Real.exp (threshold a - 3)
  · change (pull (b.matrixIn g.val c.e (panel i z)) (hol (panel i) z) +
      matrix (t • adjust i a) z).PosDef
    rw [matrix_smul ((smooth_adjust i a z).of_le (by simp)),small_matrix i a hs]
    have hd : matrix directionWeight z =
        pull (FubiniStudy.curvature 1 (Slice.first n 1 z)) (hol (Slice.first n 1) z) :=
      direction_pull z
    rw [hd,← scaled_pull]
    exact joint_positive (downstairs_pos c g hz) ((FubiniStudy.fs_posDef _).smul ht) _ _
      (panel_joint i z)
  have hn : z (Fin.last n) ≠ 0 := by
    intro he
    apply hs
    rw [panel_sq,he,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_mul]
    exact Real.exp_pos _
  have hd : (hol (panel i) z).det ≠ 0 := by
    rw [panel_det]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ hn)
  rw [inner_off c g i a t hn]
  exact (Sylvester.posDef_pull _ hd).mpr (h _ hz (not_lt.mp hs))

theorem inner_smooth (a t : ℝ) {z : H (n+1)} (hz : panel i z ∈ c.e.target) :
    Smooth (innerField c g i a t) z := by
  have h₁ := smooth_pull (g.property.2 c.e c.admitted _ hz) (panel_good i z)
  have h₂ : ContDiffAt ℝ ∞ (t • adjust i a) z := contDiffAt_const.smul (smooth_adjust i a z)
  exact fun j k => (h₁ j k).add (Chain.hessian_smooth h₂ j k)

theorem inner_closed (hg : g.Kahler) (a t : ℝ) {z : H (n+1)}
    (hz : panel i z ∈ c.e.target) :
    extDeriv (NormalCoordinates.form (innerField c g i a t)) z = 0 := by
  have hs := g.property.2 c.e c.admitted _ hz
  have hp := panel_good i z
  have h₀ := (g.closed_iff c.admitted (c.e.map_target hz)).mp (hg _)
  rw [c.e.right_inv hz] at h₀
  have h₂ : ContDiffAt ℝ ∞ (t • adjust i a) z := contDiffAt_const.smul (smooth_adjust i a z)
  refine Chain.add_hessian_closed h₂ (smooth_pull hs hp) ?_
  rw [exterior_pull hs hp,h₀]
  rfl

variable [T1Space X]

theorem panel_mem {z : H (n+1)} (hz : z ∈ (raw c i).target) :
    panel i z ∈ c.e.target := by
  rw [← raw_projection c i hz]
  exact c.e.map_source ((raw c i).map_target hz).1

theorem off_nonzero {z : H (n+1)} (hz : z ∈ (raw c i).target)
    (hn : (raw c i).symm z ∈ c.divisorᶜ) : z (Fin.last n) ≠ 0 := by
  have h := mt (raw_locus c i ((raw c i).map_target hz)).mpr hn
  rwa [(raw c i).right_inv hz] at h

def innerModel (hg : g.Kahler) (ht : 0 < t) (h : Stable c g a t)
    {z : H (n+1)} (hz : z ∈ (raw c i).target) :
    Model (c.pure b) c.divisorᶜ (reference c g a t) (raw c i) z where
  field := innerField c g i a t
  pos := inner_positive c g i ht h (panel_mem c i hz)
  closed := inner_closed c g i hg a t (panel_mem c i hz)
  near := by
    filter_upwards [(raw c i).open_target.eventually_mem hz] with w hw
    exact ⟨inner_smooth c g i a t (panel_mem c i hw),fun hn =>
      (inner_off c g i a t (off_nonzero c i hw hn)).trans (inside c g a t i hw).symm⟩

end Kahler
end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.Kahler.inner_off
#print axioms KT3.CI.DP.Blow.Kahler.inner_positive
#print axioms KT3.CI.DP.Blow.Kahler.inner_smooth
#print axioms KT3.CI.DP.Blow.Kahler.inner_closed
#print axioms KT3.CI.DP.Blow.Kahler.innerModel
