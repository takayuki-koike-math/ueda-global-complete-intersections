module

public import NormalComplexOrientation

/-! # The two partial derivatives in positively oriented coordinates -/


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


theorem vertical_not_conjugate (f : H d × ℂ → H (d+1)) (b : H d)
    (L : ℂ →L[ℝ] H (d+1))
    (hh : DifferentiableAt ℂ (fun v => f (v,0)) b)
    (hv : HasFDerivAt (fun z => f (b,z)) L 0)
    (ha : ∀ z : ℂ, L z = conj z • L 1)
    (hd : DifferentiableAt ℝ (pairedCoords d ∘ f ∘ cartesian d)
      ((cartesian d).symm (b,0)))
    (hp : 0 < (fderiv ℝ (pairedCoords d ∘ f ∘ cartesian d)
      ((cartesian d).symm (b,0))).det) : False := by
  let g := pairedCoords d ∘ f ∘ cartesian d
  let w := (cartesian d).symm (b,0)
  let T := fderiv ℝ g w
  have hf : HasFDerivAt f
      ((pairedCoords d).symm.toContinuousLinearMap.comp
        (T.comp (cartesian d).symm.toContinuousLinearMap)) (b,0) := by
    have h := (pairedCoords d).symm.hasFDerivAt.comp (b,0)
      (hd.hasFDerivAt.comp (b,0) (cartesian d).symm.hasFDerivAt)
    apply h.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun v => by simp
  apply not_conjugate T hp
  · have ih : HasFDerivAt (fun v : H d => (v,(0 : ℂ))) (ContinuousLinearMap.inl ℝ _ _) b :=
      (ContinuousLinearMap.inl ℝ (H d) ℂ).hasFDerivAt
    have e := (hf.comp b ih).unique (hh.hasFDerivAt.restrictScalars ℝ)
    have E (v : H d) : splitMap T (v,0) = fderiv ℂ (fun x => f (x,0)) b v :=
      DFunLike.congr_fun e v
    intro z v
    rw [E,E,map_smul]
  · have iv : HasFDerivAt (fun z : ℂ => (b,z)) (ContinuousLinearMap.inr ℝ _ _) 0 := by
      exact (hasFDerivAt_const b (0 : ℂ)).prodMk (hasFDerivAt_id (0 : ℂ))
    have e := (hf.comp 0 iv).unique hv
    have E (z : ℂ) : splitMap T (0,z) = L z := DFunLike.congr_fun e z
    intro z
    rw [E,E,ha z]

end ANNS.BoxFormStokes.Polar
#print axioms ANNS.BoxFormStokes.Polar.vertical_not_conjugate
