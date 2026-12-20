import ExteriorPolarCover
import ANNS.ChapterIII.FormOverlap

/-! # Pulling an ANNS line-valued form through two integration charts

On a common point the real pullback has exactly the original holomorphic
frame coefficient. The chain rule accounts for both coordinate changes.
-/
namespace KT3.SerreTube
open Filter Topology TopologicalSpace ANNS
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.Bidegree
open ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped ContDiff Manifold Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7000
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 210000

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {p q : ℕ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Object A 1}

theorem pullLocal_change (k : ℕ) (v : V.data.Form ⊤ p q) (a b : V.data.Inside ⊤)
    {φ : E → H a.val.dim} {ψ : E → H b.val.dim} {τ : E → E} {z : E} {x : X}
    (ha : x ∈ a.val.base) (hb : x ∈ b.val.base)
    (hf : DifferentiableAt ℝ φ z) (hg : DifferentiableAt ℝ ψ (τ z))
    (ht : DifferentiableAt ℝ τ z) (he : φ z = a.val.e x)
    (hc : ψ ∘ τ =ᶠ[𝓝 z] a.val.coords b.val ∘ φ) :
    pullLocal φ k (v.val a 0) z = a.val.coefficient b.val 0 0 x •
      FormPullback.pullback τ (pullLocal ψ k (v.val b 0)) z := by
  have hd : DifferentiableAt ℂ (a.val.coords b.val) (φ z) := by
    rw [he]
    apply AnalyticAt.differentiableAt
    apply a.val.analytic (a.val.to_domain ha)
    rw [a.val.e.left_inv (a.val.source ha)]
    exact Atlas.good_chart b.val.admitted (b.val.source hb)
  have hJ := hc.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z hg ht, fderiv_comp z (hd.restrictScalars ℝ) hf,
    (hd.hasFDerivAt.restrictScalars ℝ).fderiv,he] at hJ
  have ht' : ψ (τ z) = b.val.e x := by
    change (ψ ∘ τ) z = _
    rw [hc.eq_of_nhds,Function.comp_apply,he]
    exact congrArg b.val.e (a.val.e.left_inv (a.val.source ha))
  have hval := Presentation.Form.point_change v a.val b.val ha hb (by trivial) 0
  rw [Fin.sum_univ_one,Presentation.Form.point_eq _ _ a.property ha,
    Presentation.Form.point_eq _ _ b.property hb] at hval
  unfold pullLocal FormPullback.pullback
  rw [he,ht']
  change (Frame.realize k (a.val.atPoint x (v.val a) 0)).compContinuousLinearMap _ =
    _ • ((Frame.realize k (b.val.atPoint x (v.val b) 0)).compContinuousLinearMap
      (fderiv ℝ ψ (τ z))).compContinuousLinearMap (fderiv ℝ τ z)
  rw [hval,map_smul]
  ext w
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.smul_apply, Jacobian.hol, ← Frame.realize_pull]
  have hj (e : E) : fderiv ℝ ψ (τ z) (fderiv ℝ τ z e) =
      fderiv ℂ (a.val.coords b.val) (a.val.e x) (fderiv ℝ φ z e) :=
    congrArg (fun L => L e) hJ
  simp only [Function.comp_def,hj]

end
end KT3.SerreTube
#print axioms KT3.SerreTube.pullLocal_change
