import DPKahlerExtend
import DPKahlerLog

/-! # Coordinate changes for the metric pulled back by the blow-down map -/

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

section Lift

variable {Y : Type} [TopologicalSpace Y] {B : Atlas Y}
  (u : B.Pure n) (F : Y → X) (d : OpenPartialHomeomorph X (H n)) (G : H n → Mat n)

def liftMatrix (y : Y) : Mat n :=
  pull (G (d (F y))) (hol (d ∘ F ∘ (u.coord y).symm) (u.coord y y))

theorem lift_at (h : B.Regular A F) (hd : A.Admits ⟨n,d⟩)
    {e : OpenPartialHomeomorph Y (H n)} (he : B.Admits ⟨n,e⟩)
    {y : Y} (hy : y ∈ e.source) (hx : F y ∈ d.source) :
    pull (liftMatrix u F d G y) (hol (between e (u.coord y)) (e y)) =
      pullMetric G (d ∘ F ∘ e.symm) (e y) := by
  let a := u.coord y
  let l := d ∘ F ∘ a.symm
  let r := between e a
  have hl : AnalyticAt ℂ l (r (e y)) := by
    rw [show r (e y) = a y from trans_at hy a]
    exact ((coordinates (u.admitted y) hd (u.mem y) hx).mp (h y)).2
  have hr : AnalyticAt ℂ r (e y) := (transition he (u.admitted y)).forward _ (at_point hy (u.mem y))
  have eq : l ∘ r =ᶠ[𝓝 (e y)] d ∘ F ∘ e.symm := by
    filter_upwards [r.open_source.eventually_mem (at_point hy (u.mem y))] with z hz
    exact congrArg (d ∘ F) (a.left_inv hz.2)
  have e₁ := hol_comp hl.differentiableAt hr.differentiableAt
  have e₂ : hol (l ∘ r) (e y) = hol (d ∘ F ∘ e.symm) (e y) := by
    unfold hol
    rw [eq.fderiv_eq]
  rw [show r (e y) = a y from trans_at hy a,e₂] at e₁
  change pull (pull (G (d (F y))) (hol l (a y))) (hol r (e y)) =
    pull (G (d (F (e.symm (e y))))) (hol (d ∘ F ∘ e.symm) (e y))
  rw [← pull_mul,e.left_inv hy,e₁]

theorem lift_base (b : A.Pure n) (g : Fundamental.Metric b)
    (h : B.Regular A F) (hd : A.Admits ⟨n,d⟩)
    {y : Y} (hx : F y ∈ d.source) :
    liftMatrix u F d (b.matrixIn g.val d) y =
      liftMatrix u F (b.coord (F y)) (b.matrixIn g.val (b.coord (F y))) y := by
  let e := u.coord y
  let a := b.coord (F y)
  let r := d ∘ F ∘ e.symm
  let l := between d a
  have hr : AnalyticAt ℂ r (e y) :=
    ((coordinates (u.admitted y) hd (u.mem y) hx).mp (h y)).2
  have hz : r (e y) = d (F y) := congrArg (d ∘ F) (e.left_inv (u.mem y))
  have hl : AnalyticAt ℂ l (r (e y)) := by
    rw [hz]
    exact (transition hd (b.admitted _)).forward _ (at_point hx (b.mem _))
  have eq : l ∘ r =ᶠ[𝓝 (e y)] a ∘ F ∘ e.symm := by
    filter_upwards [(e.tendsto_symm (u.mem y)).eventually
      ((h y).1.eventually (d.open_source.eventually_mem hx))] with z hz'
    exact congrArg a (d.left_inv hz')
  have e₁ := hol_comp hl.differentiableAt hr.differentiableAt
  have e₂ : hol (l ∘ r) (e y) = hol (a ∘ F ∘ e.symm) (e y) := by
    unfold hol
    rw [eq.fderiv_eq]
  rw [hz,e₂] at e₁
  have hm := b.matrix_change g.val hd (b.admitted _) (at_point hx (b.mem (F y)))
  change _ = pull (b.matrixIn g.val a (l (d (F y)))) (hol l (d (F y))) at hm
  rw [show l (d (F y)) = a (F y) from trans_at hx a] at hm
  unfold liftMatrix
  rw [hm,← pull_mul]
  exact congrArg (pull (b.matrixIn g.val a (a (F y)))) e₁.symm

end Lift

end Kahler
end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.Kahler.lift_at
#print axioms KT3.CI.DP.Blow.Kahler.lift_base
