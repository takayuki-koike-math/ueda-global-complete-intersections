import ANNS.ChapterIII.OhsawaTrivialMetric
import ANNS.ChapterIII.LogSumPoles
import ANNS.ChapterIII.PshHessian

/-! # Smoothness and Levi semipositivity of the weight of a finite family of sections

Away from the common zero set, the extended plurisubharmonic logarithm of
ANNS III.2.89 agrees with the ordinary real logarithm. Applying III.2.81
there gives the matrix used to compute curvature in an arbitrary frame.
-/

open TopologicalSpace Filter
open scoped Topology Classical ContDiff ComplexOrder
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ComplexTangent Plurisubharmonic
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6000
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 100000

namespace KT3.CI.Semi
noncomputable section

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X}
    {n r : ℕ} {f : Fin r → X → ℂ}

private theorem sum_smooth {F : Fin r → H n → ℂ} {y : H n}
    (h : ∀ i, AnalyticAt ℂ (F i) y) :
    ContDiffAt ℝ ∞ (fun z => ∑ i, ‖F i z‖ ^ 2) y :=
  ContDiffAt.sum (f := fun i z => ‖F i z‖ ^ 2)
    (fun i _ => ((h i).contDiffAt.restrict_scalars ℝ).norm_sq ℂ)

theorem bergman_smooth (h : ∀ i, A.Good (f i) x) :
    A.RealCAt ∞ (fun z => ∑ i, ‖f i z‖ ^ 2) x :=
  sum_smooth (F := fun i => f i ∘ (A.chart x).e.symm) h

theorem bergman_levi (b : A.Pure n) (h : ∀ i, A.Good (f i) x)
    (hp : 0 < ∑ i, ‖f i x‖ ^ 2) :
    (Ohsawa.levi b (fun z => Real.log (∑ i, ‖f i z‖ ^ 2)) x).PosSemidef := by
  let F (i : Fin r) := f i ∘ (b.coord x).symm
  let y := b.coord x x
  let s (z : H n) := ∑ i, ‖F i z‖ ^ 2
  have ha (i : Fin r) : AnalyticAt ℂ (F i) y :=
    (Atlas.good_iff (b.admitted x) (b.mem x)).mp (h i)
  have hy : 0 < s y := by
    simpa only [s,F,y,Function.comp_apply,(b.coord x).left_inv (b.mem x)] using hp
  have hn : Nonempty (Fin r) := by
    by_contra! hr
    simp [s] at hy
  obtain ⟨U,hu,ho,hy'⟩ := mem_nhds_iff.mp
    (((sum_smooth ha).continuousAt.eventually (lt_mem_nhds hy)).and
      (eventually_all.mpr fun i => (ha i).eventually_analyticAt))
  have hs : ContDiffOn ℝ 2 (fun z => Real.log (s z)) U :=
    fun _ hz => (((sum_smooth (hu hz).2).log (hu hz).1.ne').of_le (by simp)).contDiffWithinAt
  apply (proposition_2_81 ho hs).mp _ y hy'
  refine (Poles.log_sum_psh ho F (fun i _ hz => (hu hz).2 i)).congr ho ?_
  intro z hz
  have hz' : Poles.sumSq (fun i => F i z) ≠ 0 := (hu hz).1.ne'
  change Poles.potential (fun i => F i z) = Plane.ofReal (fun w => Real.log (s w)) z
  rw [Poles.potential,ite_eq_right hz']
  rfl

end
end KT3.CI.Semi
#print axioms KT3.CI.Semi.bergman_smooth
#print axioms KT3.CI.Semi.bergman_levi
