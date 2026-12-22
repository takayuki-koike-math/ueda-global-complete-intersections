import DPStrictOrder
import DPCanonicalStrict
import DPCanonicalFano

/-! # Rank of the residual equations together with the exceptional coordinate -/
open TopologicalSpace Filter Set CategoryTheory
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7800
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Strict
noncomputable section
variable {r m n : ℕ}

variable (f : ProjectiveAtlas.Frame (H (r+1)) r)
    (L : H (r+1) →L[ℂ] H m) (u : H r)

/-- In the affine chart the kernel direction is available to cancel
the pivot component without altering the value of the differential. -/
theorem affine_onto (hs : Function.Surjective L) (hz : L (vector f u) = 0)
    (y : H m) : ∃ v : H r, L (f.symm (0,v)) = y := by
  obtain ⟨w,hw⟩ := hs y
  let x := w - lead f w • vector f u
  have he : lead f x = 0 := by
    simp [x,map_sub,map_smul,lead_vector]
  have eq : f x = (0,rest f x) := Prod.ext he rfl
  refine ⟨rest f x,?_⟩
  rw [← eq,f.symm_apply_apply]
  simp [x,map_sub,map_smul,hz,hw]

theorem joint_onto (hs : Function.Surjective L) (hz : L (vector f u) = 0)
    {G : H r × ℂ → H m × ℂ} (hg : DifferentiableAt ℂ G (u,0))
    (ht : ∀ v, G (v,0) = (L (vector f v),0)) (he : ∀ x, (G x).2 = x.2) :
    Function.Surjective (fderiv ℂ G (u,0)) := by
  let D := fderiv ℂ G (u,0)
  let j := ContinuousLinearMap.inl ℂ (H r) ℂ
  let k := ContinuousLinearMap.inr ℂ ℂ (H r)
  let p := ContinuousLinearMap.snd ℂ (H m) ℂ
  let l := ContinuousLinearMap.snd ℂ (H r) ℂ
  let i := ContinuousLinearMap.inl ℂ (H m) ℂ
  let B := i.comp (L.comp (f.symm.toContinuousLinearMap.comp k))
  have e : G ∘ j = fun v => (L (vector f 0), (0 : ℂ)) + B v := by
    funext v
    rw [Function.comp_apply,show j v = (v,0) from rfl,ht]
    change (_,_) = (_,_) + (L (f.symm (0,v)),(0 : ℂ))
    simp only [Prod.mk_add_mk,vector,← map_add,zero_add,add_zero]
  have hD : D.comp j = B := by
    have h := hg.hasFDerivAt.comp u j.hasFDerivAt
    rw [e] at h
    exact h.unique ((hasFDerivAt_const _ _).add B.hasFDerivAt |>.congr_fderiv (zero_add _))
  have h2 : p.comp D = l := by
    have h := p.hasFDerivAt.comp (u,0) hg.hasFDerivAt
    rw [show p ∘ G = l from funext he] at h
    exact h.unique l.hasFDerivAt
  rintro ⟨y,t⟩
  obtain ⟨v,hv⟩ := affine_onto f L u hs hz (y - (D (0,t)).1)
  refine ⟨j v + (0,t),?_⟩
  have eq : D (j v) = (y - (D (0,t)).1,0) :=
    (DFunLike.congr_fun hD v).trans (Prod.ext hv rfl)
  change D _ = _
  rw [map_add,eq]
  exact Prod.ext (sub_add_cancel _ _) ((zero_add _).trans (DFunLike.congr_fun h2 (0,t)))

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.affine_onto
#print axioms KT3.CI.DP.Strict.joint_onto
