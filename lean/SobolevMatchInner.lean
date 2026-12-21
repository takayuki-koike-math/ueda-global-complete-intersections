import SobolevMatchVolume

/-! # The square partition and the global metric integral -/
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.SmoothBundle ANNS.SmoothBundle.CoordinateCover Bundle MeasureTheory Set
open ComplexTangent HodgeVolume
open scoped ContDiff Manifold ComplexConjugate
namespace KT3.SobolevMatch
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6500
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 230000

variable {X : Type} [TopologicalSpace X] {n m r : ℕ} [ChartedSpace (Fin n → ℝ) X]
    {B : X → Type} [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    {A : Atlas X} (b : A.Pure m)

namespace Realization
variable {C b} (R : Realization C b)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j => (C.chart j).source))
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)
    (gx : Fundamental.Metric b)

theorem weighted (u v : C.compatible) (i : P.Index) {y : Fin n → ℝ}
    (hy : y ∈ (C.chart (P.chart i)).target) :
    let x := (C.chart (P.chart i)).symm y
    C.sobolevMetricInnerIntegrand P g (R.density gx) u v i y =
      ((R.density gx).density (P.chart i) y : ℂ) *
        (((P.weight i x)^2 : ℝ) * (g.form x).inner (C.glue u x) (C.glue v x)) := by
  let x := (C.chart (P.chart i)).symm y
  let a := (P.weight i x : ℂ)
  rw [sobolevMetricInnerIntegrand,C.sobolevVector_fiber P u i hy,
    C.sobolevVector_fiber P v i hy,(g.form x).smul_left,
    (g.form x).conj_inner_symm (C.glue u x) (a • C.glue v x) |>.symm,
    (g.form x).smul_left,map_mul,(g.form x).conj_inner_symm]
  simp only [x,a,Complex.conj_ofReal,Complex.ofReal_mul,pow_two,mul_assoc]

variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [T2Space X]

theorem integral (u v : C.compatible) (f : X → ℂ) (hf : Continuous f)
    (he : ∀ x, (g.form x).inner (C.glue u x) (C.glue v x) = f x) :
    C.sobolevMetricInner P g (R.density gx) u v = ∫ x, f x ∂dV gx := by
  let w := fun (i : P.Index) (x : X) => (((P.weight i x)^2 : ℝ) : ℂ) * f x
  have hc (i : P.Index) : Continuous (w i) :=
    (Complex.continuous_ofReal.comp ((P.weight i).property.continuous.pow 2)).mul hf
  have hi (i : P.Index) : Integrable (w i) (dV gx) :=
    (hc i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have sum : f = fun x => ∑ i, w i x := by
    funext x
    simp only [w,← Finset.sum_mul,← Complex.ofReal_sum,P.sum_sq,Complex.ofReal_one,one_mul]
  rw [sobolevMetricInner]
  conv_rhs => rw [sum,integral_finsetSum _ (fun i _ => hi i)]
  apply Finset.sum_congr rfl
  intro i _
  have hz : ∫ x in tsupport (P.weight i), w i x ∂dV gx = ∫ x, w i x ∂dV gx := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [w,image_eq_zero_of_notMem_tsupport hx]
  rw [← hz,R.integrate gx (P.chart i) (P.compact i).measurableSet (P.subordinate i)
    (hc i).stronglyMeasurable]
  apply setIntegral_congr_fun (C.sobolevCarrier_compact P i).measurableSet
  intro y hy
  dsimp only [w]
  rw [R.weighted P g gx u v i (C.sobolevCarrier_subset P i hy)]
  simp only [he]

end Realization
end
end KT3.SobolevMatch
#print axioms KT3.SobolevMatch.Realization.weighted
#print axioms KT3.SobolevMatch.Realization.integral
