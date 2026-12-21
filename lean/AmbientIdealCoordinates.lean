import ANNS.ChapterIII.SubmersionForm
import ANNS.ChapterIII.NewCoordinates
import ANNS.ChapterIII.AtlasLinearMaps

/-! # Admitted holomorphic charts with prescribed transverse coordinates

The given submersion is retained on the whole source of the chart.
The source can be required to lie in any prescribed neighborhood.
-/

open CategoryTheory Filter TopologicalSpace
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6400

namespace KT3.LocalChoice
noncomputable section
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {d r : ℕ}
    {x : X} {U : Set X}

theorem vector_chart (b : A.Pure (d+r)) (hu : U ∈ 𝓝 x) {w : X → H r}
    (hw : A.Good w x) (hz : w x = 0)
    (hd : Function.Surjective (fderiv ℂ (w ∘ (b.coord x).symm) (b.coord x x))) :
    ∃ c : OpenPartialHomeomorph X (H (d+r)), A.Admits ⟨d+r,c⟩ ∧ x ∈ c.source ∧
      c.source ⊆ U ∧ c x = 0 ∧ ∀ y ∈ c.source, Slice.last d r (c y) = w y := by
  let a := b.coord x
  have hx : x ∈ a.source := b.mem x
  have hw' : AnalyticAt ℂ (w ∘ a.symm) (a x) :=
    (Atlas.good_iff (b.admitted x) hx).mp hw
  have hz' : (w ∘ a.symm) (a x) = 0 := by rw [Function.comp_apply,a.left_inv hx,hz]
  have hd' : a.symm ⁻¹' U ∈ 𝓝 (a x) := (a.tendsto_symm hx) hu
  obtain ⟨m,hm,e,he,hs,hz₀,hf,hg,hl⟩ :=
    Slice.submersion_form hw' hd hz' hd'
  have heq : m = d := by omega
  subst m
  refine ⟨a.trans e,(b.admitted x).post hf hg,⟨hx,he⟩,?_,hz₀,?_⟩
  · intro y hy
    have h : a.symm (a y) ∈ U := hs hy.2
    rwa [a.left_inv hy.1] at h
  · intro y hy
    exact (hl (a y)).trans (congrArg w (a.left_inv hy.1))

theorem scalar_chart (b : A.Pure (d+1)) (hu : U ∈ 𝓝 x) {w : X → ℂ}
    (hw : A.Good w x) (hz : w x = 0)
    (hd : fderiv ℂ (w ∘ (b.coord x).symm) (b.coord x x) ≠ 0) :
    ∃ c : OpenPartialHomeomorph X (H (d+1)), A.Admits ⟨d+1,c⟩ ∧ x ∈ c.source ∧
      c.source ⊆ U ∧ c x = 0 ∧ ∀ y ∈ c.source, w y = Slice.last d 1 (c y) 0 := by
  let a := b.coord x
  let e : H 1 ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  let D := fderiv ℂ (w ∘ a.symm) (a x)
  have hD : Function.Surjective D := by
    obtain ⟨v,hv⟩ : ∃ v, D v ≠ 0 := by
      by_contra! h
      exact hd (ContinuousLinearMap.ext h)
    intro z
    exact ⟨(z / D v) • v,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hv]⟩
  have h' : AnalyticAt ℂ (w ∘ a.symm) (a x) :=
    (Atlas.good_iff (b.admitted x) (b.mem x)).mp hw
  have hs : Function.Surjective (fderiv ℂ (e.symm ∘ (w ∘ a.symm)) (a x)) := by
    rw [fderiv_comp _ e.symm.differentiableAt h'.differentiableAt,e.symm.hasFDerivAt.fderiv]
    exact e.symm.surjective.comp hD
  obtain ⟨c,hc,hx,hU,hz₀,hl⟩ := vector_chart b hu (w := e.symm ∘ w)
    (hw.postcomp (e.symm.analyticAt _)) (by rw [Function.comp_apply,hz,map_zero]) hs
  refine ⟨c,hc,hx,hU,hz₀,fun y hy => ?_⟩
  change w y = e (Slice.last d 1 (c y))
  rw [hl y hy,Function.comp_apply,e.apply_symm_apply]

end
end KT3.LocalChoice
#print axioms KT3.LocalChoice.vector_chart
#print axioms KT3.LocalChoice.scalar_chart
