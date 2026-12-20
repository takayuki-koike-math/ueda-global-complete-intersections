import ExteriorLocal
import ANNS.ChapterIII.CupChartExterior
import ANNS.ChapterI.SmoothFormPullback

/-! # Pulling back ANNS III local forms to the real integration charts -/
namespace KT3.SerreTube
open ANNS.ScalarExteriorProduct Step2Flat Filter Topology TopologicalSpace
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.Bidegree
open Bidegree.WithFrame Matrix
open scoped ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n k q : ℕ} {U : Opens (H n)} {T : Set E} {z : E} {φ : E → H n}

/-- Real expression of an exterior-algebra valued form in coordinates φ. -/
def pullLocal (φ : E → H n) (k : ℕ) (a : Local U) : E → Form E k :=
  ANNS.FormPullback.pullback φ (fun y => Frame.realize k (evaluate U y a))

private theorem local_smooth (a : Local U) :
    ContDiffOn ℝ ∞ (fun y => Frame.realize k (evaluate U y a)) U :=
  Frame.chart_smooth a

theorem pullLocal_smooth (k : ℕ) (a : Local U) (ho : IsOpen T)
    (hφ : ContDiffOn ℝ ∞ φ T) (hm : Set.MapsTo φ T U) :
    ContDiffOn ℝ ∞ (pullLocal φ k a) T :=
  ANNS.FormPullback.pullback_smooth φ _ ho hφ (local_smooth a) hm

theorem pullLocal_d (k : ℕ) (a : Local U)
    (hφ : ContDiffAt ℝ ∞ φ z) (hz : φ z ∈ U) :
    extDeriv (pullLocal φ k a) z = pullLocal φ (k+1) (Bidegree.d (direction U) a) z := by
  have ha := ((local_smooth (k := k) a).contDiffAt
    (U.isOpen.mem_nhds hz)).differentiableAt (by simp)
  have he : extDeriv (fun y => Frame.realize k (evaluate U y a)) (φ z) =
      Frame.realize (k+1) (evaluate U (φ z) (Bidegree.d (direction U) a)) :=
    Frame.chartForm_d a hz
  rw [pullLocal, ANNS.FormPullback.pullback_extDeriv _ _ ha hφ,
    ANNS.FormPullback.pullback, he]
  rfl

theorem pullLocal_top (k : ℕ) {a : Local U}
    (ha : a ∈ forms (Scalar U) n n q) (hφ : ContDiffAt ℝ ∞ φ z) (hz : φ z ∈ U) :
    extDeriv (pullLocal φ k a) z = pullLocal φ (k+1) (onForms U .anti a) z := by
  have ht : ofType (n+1) q (evaluate U (φ z) (onForms U .hol a)) :=
    evaluate_type (hol_shift (partialOp (direction U) .hol) ha) hz
  have he : Bidegree.d (direction U) a = onForms U .hol a + onForms U .anti a := rfl
  rw [pullLocal_d k a hφ hz, he, pullLocal, ANNS.FormPullback.pullback,
    map_add, FiberHodge.excess ht (by omega), zero_add]
  rfl

theorem pullLocal_value (k : ℕ) (a : Local U) (L : E ≃L[ℝ] H n)
    (hL : fderiv ℝ φ z = L.toContinuousLinearMap) :
    pullLocal φ k a z = readAlt L k (evaluate U (φ z) a) := by
  rw [pullLocal, ANNS.FormPullback.pullback, hL]
  rfl

private theorem covector_expansion (a : H n →L[ℂ] ℂ) (v : H n) :
    a v = (fun j => a (Pi.single j 1)) ⬝ᵥ v := by
  have h : v = ∑ i, v i • (Pi.single i (1:ℂ) : H n) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = a (∑ i, v i • (Pi.single i (1:ℂ) : H n)) := congrArg a h
    _ = _ := by rw [map_sum, dotProduct_comm]; simp [dotProduct]

theorem pullLocal_hol (L : E ≃L[ℝ] H n) (hL : fderiv ℝ φ z = L.toContinuousLinearMap)
    (hφ : DifferentiableAt ℝ φ z) {f : H n → ℂ} (hf : DifferentiableAt ℂ f (φ z)) :
    ∃ h : Alg n, ofType 1 0 h ∧ Step2Flat.dc (f ∘ φ) z = readAlt L 1 h := by
  let a := fderiv ℂ f (φ z)
  let u : H n := fun j => a (Pi.single j 1)
  refine ⟨gen .hol u, ?_, ?_⟩
  · have ht := pure_mem (1:ℂ) (Fin.cons u (0 : Fin 0 → H n)) (0 : Fin 0 → H n)
    rw [word_succ,word_zero,word_zero,mul_one,mul_one] at ht
    exact ht
  · ext e
    change fderiv ℝ (f ∘ φ) z (e 0) = readAlt L 1 (gen .hol u) e
    have he : e = fun _ => e 0 := funext fun i => congrArg e (Subsingleton.elim _ _)
    rw [fderiv_comp z (hf.restrictScalars ℝ) hφ, (hf.hasFDerivAt.restrictScalars ℝ).fderiv,
      hL, he, gen, ← oneToLinear_apply, readAlt_one, Frame.hol]
    exact covector_expansion a (L (e 0))

end
end KT3.SerreTube
#print axioms KT3.SerreTube.pullLocal_hol
#print axioms KT3.SerreTube.pullLocal_d
#print axioms KT3.SerreTube.pullLocal_top
