module

public import NormalCartesian

/-! # Orienting a normal complex coordinate by conjugation -/

@[expose] public section
noncomputable section
open Function Filter Topology
open scoped ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 760000

namespace ANNS.BoxFormStokes.Polar
open ANNS.ChapterIII.ComplexTangent

def normal : Bool → ℂ ≃L[ℝ] ℂ
  | false => ContinuousLinearEquiv.refl ℝ ℂ
  | true => Complex.conjCLE

theorem normal_norm (s : Bool) (z : ℂ) : ‖normal s z‖ = ‖z‖ := by
  cases s <;> simp [normal]

theorem conj_det : Complex.conjCLE.toContinuousLinearMap.det = -1 := by
  let L := Complex.equivRealProdCLM.symm
  let I := LinearMap.id (R := ℝ) (M := ℝ)
  have h : Complex.conjCLE.toContinuousLinearMap.toLinearMap =
      L.toLinearEquiv.toLinearMap.comp
        ((I.prodMap ((-1 : ℝ) • I)).comp L.toLinearEquiv.symm.toLinearMap) := by
    apply LinearMap.ext
    intro z
    change conj z = Complex.equivRealProdCLM.symm (z.re,(-1:ℝ) * z.im)
    rw [Complex.equivRealProdCLM_symm_apply]
    apply Complex.ext <;> simp
  rw [ContinuousLinearMap.det,h,LinearMap.det_conj,LinearMap.det_prodMap,LinearMap.det_smul]
  simp [I]

def reflect (d : ℕ) (s : Bool) : Model (2*d+1) ≃L[ℝ] Model (2*d+1) :=
  (cartesian d).trans (((ContinuousLinearEquiv.refl ℝ (H d)).prodCongr (normal s)).trans
    (cartesian d).symm)

theorem reflect_det (d : ℕ) (s : Bool) :
    (reflect d s).toContinuousLinearMap.det = if s then -1 else 1 := by
  let I := LinearMap.id (R := ℝ) (M := H d)
  let D := (normal s).toContinuousLinearMap.toLinearMap
  change LinearMap.det _ = _
  refine (LinearMap.det_conj (I.prodMap D) (cartesian d).symm.toLinearEquiv).trans ?_
  rw [LinearMap.det_prodMap,show I.det = 1 from LinearMap.det_id,one_mul]
  cases s
  · exact LinearMap.det_id
  · exact conj_det

theorem reflect_base (d : ℕ) (s : Bool) (w : Model (2*d+1)) :
    cartesian d (reflect d s w) = ((cartesian d w).1,normal s (cartesian d w).2) :=
  (cartesian d).apply_symm_apply _

theorem reflect_fix (d : ℕ) (s : Bool) (z : Model (2*d+1))
    (hz : (cartesian d z).2 = 0) : reflect d s z = z := by
  apply (cartesian d).injective
  rw [reflect_base,hz,map_zero]
  exact Prod.ext rfl hz.symm

variable {d : ℕ} {z : Model (2*d+1)}
    {f g : Model (2*d+1) → Model (2*d+1)}

theorem jac_ne_of_local_inverse (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g (f z)) (he : g ∘ f =ᶠ[𝓝 z] id) :
    (fderiv ℝ f z).det ≠ 0 := by
  have h : (fderiv ℝ g (f z)).det * (fderiv ℝ f z).det = 1 := by
    rw [← show (fderiv ℝ (g ∘ f) z).det = _ from
      (congrArg ContinuousLinearMap.det (fderiv_comp z hg hf)).trans (LinearMap.det_comp _ _),
      he.fderiv_eq,fderiv_id]
    exact LinearMap.det_id
  exact right_ne_zero_of_mul (h.trans_ne one_ne_zero)

theorem choose_orientation (hz : (cartesian d z).2 = 0)
    (hf : ContDiffAt ℝ 1 f z) (hn : (fderiv ℝ f z).det ≠ 0) :
    ∃ s : Bool, ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 1 (f ∘ reflect d s) w ∧
      0 < (fderiv ℝ (f ∘ reflect d s) w).det := by
  obtain ⟨s,h⟩ : ∃ s : Bool, 0 < (fderiv ℝ f z).det * (reflect d s).toContinuousLinearMap.det := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨true,by simpa only [reflect_det,ite_true,mul_neg_one,neg_pos] using h⟩
    · exact ⟨false,by simp [reflect_det,h]⟩
  have ha : ContDiffAt ℝ 1 f (reflect d s z) := by rwa [reflect_fix d s z hz]
  have hc := ha.comp z (reflect d s).contDiff.contDiffAt
  have hp : 0 < (fderiv ℝ (f ∘ reflect d s) z).det := by
    rw [fderiv_comp z (ha.differentiableAt one_ne_zero) (reflect d s).differentiableAt,
      reflect_fix d s z hz,ContinuousLinearEquiv.fderiv]
    exact h.trans_eq (LinearMap.det_comp _ _).symm
  have ht := ContinuousLinearMap.continuous_det.continuousAt.comp
    (hc.continuousAt_fderiv one_ne_zero)
  exact ⟨s,(hc.eventually (by simp)).and (ht.eventually (Ioi_mem_nhds hp))⟩

end ANNS.BoxFormStokes.Polar
#print axioms ANNS.BoxFormStokes.Polar.conj_det
#print axioms ANNS.BoxFormStokes.Polar.reflect_det
#print axioms ANNS.BoxFormStokes.Polar.jac_ne_of_local_inverse
#print axioms ANNS.BoxFormStokes.Polar.choose_orientation
