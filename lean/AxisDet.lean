module

public import NormalRead

/-! # Determinant comparison at a point of the zero section

Two parametrizations need only agree separately on the horizontal and
vertical slices through the point. Their full differentials then agree.
-/

@[expose] public section
noncomputable section
open Function Filter Topology Set
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000

namespace ANNS.BoxFormStokes.Polar
open ANNS.ChapterIII.ComplexTangent

section
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {x : E} {f g : E × ℂ → G}
    {D B : E × ℂ →L[ℝ] G}

theorem derivative_axes (hf : HasFDerivAt f D (x,0))
    (hg : HasFDerivAt g B (x,0))
    (h₁ : (fun w => f (w,0)) =ᶠ[𝓝 x] fun w => g (w,0))
    (h₂ : (fun z => f (x,z)) =ᶠ[𝓝 (0:ℂ)] fun z => g (x,z)) :
    D = B := by
  let L := ContinuousLinearMap.inl ℝ E ℂ
  let R := ContinuousLinearMap.inr ℝ E ℂ
  have hL : HasFDerivAt (fun w : E => (w,(0:ℂ))) L x := L.hasFDerivAt
  have hR : HasFDerivAt (fun z : ℂ => (x,z)) R 0 :=
    (hasFDerivAt_const (𝕜 := ℝ) x (0:ℂ)).prodMk (hasFDerivAt_id _)
  have h := (hf.comp x hL).unique ((hg.comp x hL).congr_of_eventuallyEq h₁)
  have k := (hf.comp 0 hR).unique ((hg.comp 0 hR).congr_of_eventuallyEq h₂)
  apply ContinuousLinearMap.ext
  intro w
  have a : D (w.1,0) = B (w.1,0) := DFunLike.congr_fun h w.1
  have b : D (0,w.2) = B (0,w.2) := DFunLike.congr_fun k w.2
  have e : w = (w.1,(0:ℂ)) + (0,w.2) := by simp
  exact (congrArg D e).trans (by rw [map_add,a,b,← map_add,← e])

end

variable {d : ℕ}
local notation "W" => Model (2*d+1)

theorem vertical_det {f g : W → W} {x : H d} {b : H d → H d}
    (L : ℂ →L[ℝ] ℂ)
    (hf : DifferentiableAt ℝ f ((cartesian d).symm (b x,0)))
    (hg : DifferentiableAt ℝ g ((cartesian d).symm (x,0)))
    (hb : DifferentiableAt ℝ b x)
    (hp : 0 < (fderiv ℝ f ((cartesian d).symm (b x,0))).det)
    (hq : 0 < (fderiv ℝ g ((cartesian d).symm (x,0))).det)
    (ht : 0 < (fderiv ℝ b x).det)
    (h₁ : (fun w => f ((cartesian d).symm (b w,0))) =ᶠ[𝓝 x]
      fun w => g ((cartesian d).symm (w,0)))
    (h₂ : (fun z => f ((cartesian d).symm (b x,L z))) =ᶠ[𝓝 (0:ℂ)]
      fun z => g ((cartesian d).symm (x,z))) :
    0 < L.det := by
  let T := cartesian d
  let D := fderiv ℝ f (T.symm (b x,0))
  let K := fderiv ℝ g (T.symm (x,0))
  let A := fderiv ℝ b x
  have h := HasFDerivAt.prodMap (x,(0:ℂ)) hb.hasFDerivAt L.hasFDerivAt
  have h' : DifferentiableAt ℝ f (T.symm (Prod.map b L (x,0))) := by
    simpa only [Prod.map_apply,map_zero] using hf
  have hu := h'.hasFDerivAt.comp (x,0) (T.symm.hasFDerivAt.comp (x,0) h)
  have hv := hg.hasFDerivAt.comp (x,0) T.symm.hasFDerivAt
  have hh := derivative_axes hu hv (by
    simpa only [comp_apply,Prod.map_apply,map_zero] using h₁) h₂
  simp only [Prod.map_apply,map_zero] at hh
  have ee := congrArg (fun m : H d × ℂ →L[ℝ] W => m.comp T.toContinuousLinearMap) hh
  have hd : D.toLinearMap.det * (A.toLinearMap.det * L.toLinearMap.det) = K.toLinearMap.det := by
    rw [← LinearMap.det_prodMap,← LinearMap.det_conj _ T.symm.toLinearEquiv,← LinearMap.det_comp]
    have hid : (K.comp T.symm.toContinuousLinearMap).comp T.toContinuousLinearMap = K := by
      ext w
      simp
    exact congrArg (fun m : W →L[ℝ] W => m.det) (ee.trans hid)
  exact pos_of_mul_pos_right (pos_of_mul_pos_right (hq.trans_eq hd.symm) hp.le) ht.le

end ANNS.BoxFormStokes.Polar
#print axioms ANNS.BoxFormStokes.Polar.derivative_axes
#print axioms ANNS.BoxFormStokes.Polar.vertical_det
