import InducedMetricCharts
import InducedLocal

/-! # Restriction of a Kähler metric along a holomorphic immersion

All dimensions are allowed. The chart formula is local on the overlap,
so neither a choice of a global normal frame nor an adapted chart is used.
-/

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ComplexTangent OneOne NormalCoordinates Matrix Filter
open scoped Topology ContDiff Matrix ComplexOrder

namespace KT3.InducedMetric
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {AX : Atlas X} {A : Atlas Y} {n m : ℕ} {F : Y → X}
    {bx : AX.Pure n} (by' : A.Pure m) (hf : A.Immersion AX F)
    (gx : Fundamental.Metric bx)
    {c : OpenPartialHomeomorph X (H n)} {d : OpenPartialHomeomorph Y (H m)}
    {y : Y} {z : H m}


include hf in
theorem chart_analytic (hd : A.Admits ⟨m,d⟩) (hc : AX.Admits ⟨n,c⟩)
    (hz : z ∈ d.target) (hx : F (d.symm z) ∈ c.source) :
    AnalyticAt ℂ (c ∘ F ∘ d.symm) z :=
  Atlas.coord_analytic hd hc hf.regular z hz hx

include hf in
theorem coefficients_smooth (d : OpenPartialHomeomorph Y (H m))
    (hd : A.Admits ⟨m,d⟩) (z : H m) (hz : z ∈ d.target) :
    Smooth (by'.matrixIn (coefficients by' gx F) d) z := by
  let x := F (d.symm z)
  have ha := chart_analytic hf hd (bx.admitted x) hz (bx.mem x)
  have hs := gx.property.2 _ (bx.admitted x) _ ((bx.coord x).map_source (bx.mem x))
  intro i j
  apply (InducedLocal.smooth hs ha i j).congr_of_eventuallyEq
  filter_upwards [matrix_near by' hf gx hd (bx.admitted x) hz (bx.mem x)] with w hw
  exact congrArg (fun M : Mat m => M i j) hw

def induced : Fundamental.Metric by' :=
  ⟨coefficients by' gx F,
    fun y => InducedLocal.pos (gx.property.1 (F y)) (injective by' hf bx y),
    coefficients_smooth by' hf gx⟩

/-- The metric in a source chart is computed by the rectangular Jacobian
of the immersion with respect to that chart and any ambient chart. -/
theorem induced_near (hd : A.Admits ⟨m,d⟩) (hc : AX.Admits ⟨n,c⟩)
    (hz : z ∈ d.target) (hx : F (d.symm z) ∈ c.source) :
    by'.matrixIn (induced by' hf gx).val d =ᶠ[𝓝 z]
      InducedLocal.pulled (bx.matrixIn gx.val c) (c ∘ F ∘ d.symm) :=
  matrix_near by' hf gx hd hc hz hx

theorem induced_exterior (hd : A.Admits ⟨m,d⟩) (hc : AX.Admits ⟨n,c⟩)
    (hz : z ∈ d.target) (hx : F (d.symm z) ∈ c.source) :
    extDeriv (NormalCoordinates.form (by'.matrixIn (induced by' hf gx).val d)) z =
      (extDeriv (NormalCoordinates.form (bx.matrixIn gx.val c)) (c (F (d.symm z)))).compContinuousLinearMap
        (fderiv ℝ (c ∘ F ∘ d.symm) z) := by
  have he : NormalCoordinates.form (by'.matrixIn (induced by' hf gx).val d) =ᶠ[𝓝 z]
      NormalCoordinates.form (InducedLocal.pulled (bx.matrixIn gx.val c) (c ∘ F ∘ d.symm)) := by
    filter_upwards [induced_near by' hf gx hd hc hz hx] with w hw
    rw [← Bidegree.realize11_ppForm,← Bidegree.realize11_ppForm,hw]
  rw [he.extDeriv_eq]
  exact InducedLocal.exterior (gx.property.2 _ hc _ (c.map_source hx))
    (chart_analytic hf hd hc hz hx)

theorem induced_kahler (hx : gx.Kahler) : (induced by' hf gx).Kahler := by
  intro p
  apply ((induced by' hf gx).at_point_iff p).mpr
  have hp : F ((by'.coord p).symm (by'.coord p p)) ∈ (bx.coord (F p)).source := by
    rw [(by'.coord p).left_inv (by'.mem p)]
    exact bx.mem _
  rw [induced_exterior by' hf gx (by'.admitted p) (bx.admitted (F p))
    ((by'.coord p).map_source (by'.mem p)) hp,
    (by'.coord p).left_inv (by'.mem p),(gx.at_point_iff _).mp (hx (F p))]
  rfl

end
end KT3.InducedMetric

#print axioms KT3.InducedMetric.induced
#print axioms KT3.InducedMetric.induced_near
#print axioms KT3.InducedMetric.induced_exterior
#print axioms KT3.InducedMetric.induced_kahler
