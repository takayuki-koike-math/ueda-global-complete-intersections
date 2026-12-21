import ANNS.ChapterIII.SubmersionForm

/-! # A prescribed scalar equation as the last coordinate of a product chart -/
open Filter Set
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent

namespace KT3.Normal
noncomputable section
variable {d : ℕ} {w : H (d+1) → ℂ} {p : H (d+1)}

theorem scalar_chart (hw : AnalyticAt ℂ w p) (hz : w p = 0)
    (hd : fderiv ℂ w p ≠ 0) {D : Set (H (d+1))} (hD : D ∈ 𝓝 p) :
    ∃ c : OpenPartialHomeomorph (H (d+1)) (H d × ℂ), p ∈ c.source ∧ c.source ⊆ D ∧
      c p = 0 ∧ AnalyticOnNhd ℂ c c.source ∧ AnalyticOnNhd ℂ c.symm c.target ∧
      ∀ y, (c y).2 = w y := by
  let e : H 1 ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  have sur : Function.Surjective (fderiv ℂ w p) := by
    obtain ⟨v,hv⟩ : ∃ v, fderiv ℂ w p v ≠ 0 := by
      by_contra! h
      exact hd (ContinuousLinearMap.ext h)
    intro a
    exact ⟨(a / fderiv ℂ w p v) • v,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]⟩
  have hs : Function.Surjective (fderiv ℂ (e.symm ∘ w) p) := by
    rw [fderiv_comp p e.symm.differentiableAt hw.differentiableAt, e.symm.hasFDerivAt.fderiv]
    exact e.symm.surjective.comp sur
  obtain ⟨m,hm,c,hc,hs',h0,hf,hg,hl⟩ := Slice.submersion_form
    ((e.symm.analyticAt _).comp hw) hs (by simp [hz]) hD
  have hmd : m = d := by omega
  subst m
  let L := (Slice.blocks d 1).trans ((ContinuousLinearEquiv.refl ℂ (H d)).prodCongr e)
  refine ⟨c.trans L.toHomeomorph.toOpenPartialHomeomorph,⟨hc,trivial⟩,
    fun _ hy => hs' hy.1, ?_, fun z h => (L.analyticAt _).comp (hf z h.1),
    fun z h => (hg _ h.2).comp (L.symm.analyticAt z), fun z => ?_⟩
  · change L (c p) = 0
    rw [h0,map_zero]
  · change e (Slice.last d 1 (c z)) = w z
    rw [hl,Function.comp_apply,e.apply_symm_apply]

end
end KT3.Normal
#print axioms KT3.Normal.scalar_chart
