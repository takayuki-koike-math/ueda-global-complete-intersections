module

public import PairedCartesian

/-! # A conjugate-linear normal would reverse the real orientation -/


@[expose] public section
noncomputable section
open Function
open scoped ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1100000
set_option maxRecDepth 8500

namespace ANNS.BoxFormStokes.Polar
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open Atlas.Pure
variable {d : ℕ}

variable (T : Model (2*d+1) →L[ℝ] Model (2*d+1))

def splitMap : (H d × ℂ) →ₗ[ℝ] H (d+1) :=
  (pairedCoords d).symm.toLinearEquiv.toLinearMap.comp
    (T.toLinearMap.comp (cartesian d).symm.toLinearEquiv.toLinearMap)

theorem det_of_split
    (h : ∀ (z : ℂ) v, splitMap T (z • v) = z • splitMap T v) :
    0 ≤ T.det := by
  let P := (pairedCoords d).symm.toLinearEquiv
  let U := P.toLinearMap.comp (T.toLinearMap.comp P.symm.toLinearMap)
  have hv (x : H (d+1)) : U x = splitMap T (Fin.tail x,x 0) := by
    rw [← cartesian_paired]
    change (pairedCoords d).symm (T (pairedCoords d x)) =
      (pairedCoords d).symm (T ((cartesian d).symm (cartesian d (pairedCoords d x))))
    rw [ContinuousLinearEquiv.symm_apply_apply]
  let A : H (d+1) →ₗ[ℂ] H (d+1) := {
    toFun := U
    map_add' := map_add U
    map_smul' := by
      intro z v
      rw [hv,hv]
      exact h z (Fin.tail v,v 0) }
  rw [ContinuousLinearMap.det,← LinearMap.det_conj T.toLinearMap P]
  change 0 ≤ LinearMap.det (A.restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply]
  exact Complex.normSq_nonneg _

theorem split_reflect (v : H d × ℂ) :
    splitMap (T.comp (reflect d true).toContinuousLinearMap) v =
      splitMap T (v.1,conj v.2) := by
  have he : reflect d true ((cartesian d).symm v) =
      (cartesian d).symm (v.1,conj v.2) := by
    apply (cartesian d).injective
    rw [reflect_base,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  change (pairedCoords d).symm (T (reflect d true ((cartesian d).symm v))) = _
  rw [he]
  rfl

theorem not_conjugate (hp : 0 < T.det)
    (hh : ∀ (z : ℂ) v, splitMap T (z • v,0) = z • splitMap T (v,0))
    (hv : ∀ z : ℂ, splitMap T (0,z) = conj z • splitMap T (0,1)) : False := by
  have hn : 0 ≤ (T.comp (reflect d true).toContinuousLinearMap).det := by
    apply det_of_split
    rintro z ⟨v,w⟩
    rw [split_reflect,split_reflect]
    have dec (x : H d) (y : ℂ) :
        splitMap T (x,y) = splitMap T (x,0) + splitMap T (0,y) := by
      rw [← map_add]; simp
    change splitMap T (z • v,conj (z*w)) = z • splitMap T (v,conj w)
    rw [dec,dec v,hh,hv,hv (conj w),starRingEnd_self_apply,starRingEnd_self_apply,
      smul_add,smul_smul]
  have hn := hn.trans_eq (show (T.comp (reflect d true).toContinuousLinearMap).det =
    T.det * (reflect d true).toContinuousLinearMap.det from LinearMap.det_comp _ _)
  rw [reflect_det,ite_eq_left rfl,mul_neg_one] at hn
  exact (not_le.mpr hp) (neg_nonneg.mp hn)

end ANNS.BoxFormStokes.Polar
#print axioms ANNS.BoxFormStokes.Polar.det_of_split
#print axioms ANNS.BoxFormStokes.Polar.not_conjugate
