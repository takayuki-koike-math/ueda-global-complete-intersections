import CLPTDuoGlue

/-! # Inverting a smooth change of frame on line-valued forms -/

open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical ContDiff
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open KT3.CanonicalDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 65536
namespace KT3.CI.CLPT
noncomputable section
variable {X : TopCat.{0}} {AX : Atlas X} {E L : HolBundle.Object AX 1}
    {J : Type} {W : J → Opens X} {j k : J} {x : X}

variable (D : ∀ j, Duo E L (W j)) (cov : iSup W = ⊤)
    {g : J → X → ℂ} (h : Compatible D g) (ng : ∀ j x, x ∈ W j → g j x ≠ 0)
    (sm : ∀ j, (D j).Smooth (g j))

include h ng in
theorem flip_compatible : Compatible (fun j => (D j).flip) (fun j x => (g j x)⁻¹) := by
  intro j k x hj hk
  change (g j x)⁻¹ * (D j).right.coefficient (D k).right 0 0 x =
    (D j).left.coefficient (D k).left 0 0 x * (g k x)⁻¹
  apply mul_left_cancel₀ (ng j x hj)
  rw [← mul_assoc, mul_inv_cancel₀ (ng j x hj), one_mul, ← mul_assoc, h j k x hj hk,
    mul_inv_cancel_right₀ (ng k x hk)]

include ng sm in
theorem flip_smooth (j : J) : (D j).flip.Smooth (fun x => (g j x)⁻¹) :=
  ContDiffOn.inv (sm j) (fun _ hz => ng j _ ((D j).left.from_domain hz))

variable {n p : ℕ}

include h cov ng sm in
theorem exists_rel_inv (v : (dualPresentation L).Form ⊤ n p) :
    ∃ u, Rel D g u v := by
  obtain ⟨u,hu⟩ := exists_rel _ cov (flip_compatible D h ng) (flip_smooth D ng sm) v
  refine ⟨u,?_⟩
  intro j x hx
  have he : Form.point u (D j).left x 0 = (g j x)⁻¹ • Form.point v (D j).right x 0 := hu j x hx
  rw [he,smul_smul,mul_inv_cancel₀ (ng j x hx),one_smul]

include cov ng in
theorem rel_left_unique {u w : (dualPresentation E).Form ⊤ n p}
    {v : (dualPresentation L).Form ⊤ n p} (hu : Rel D g u v) (hw : Rel D g w v) :
    u = w := by
  apply right_ext (fun j => (D j).flip) cov
  intro j x hx
  have he := congrArg (fun z => (g j x)⁻¹ • z) ((hu j x hx).symm.trans (hw j x hx))
  simp only [smul_smul,inv_mul_cancel₀ (ng j x hx),one_smul] at he
  exact he

/-- A compatible family of nowhere vanishing smooth multipliers identifies
    the spaces of global forms in each bidegree. -/
def relEquiv (n p : ℕ) :
    (dualPresentation E).Form ⊤ n p ≃ (dualPresentation L).Form ⊤ n p where
  toFun u := (exists_rel D cov h sm u).choose
  invFun v := (exists_rel_inv D cov h ng sm v).choose
  left_inv u := rel_left_unique D cov ng (exists_rel_inv D cov h ng sm _).choose_spec
    (exists_rel D cov h sm u).choose_spec
  right_inv v := right_ext D cov fun j x hx =>
    ((exists_rel D cov h sm (exists_rel_inv D cov h ng sm v).choose).choose_spec j x hx).trans
      ((exists_rel_inv D cov h ng sm v).choose_spec j x hx).symm

theorem rel_apply (u : (dualPresentation E).Form ⊤ n p) :
    Rel D g u (relEquiv D cov h ng sm n p u) := (exists_rel D cov h sm u).choose_spec

end
end KT3.CI.CLPT

#print axioms KT3.CI.CLPT.flip_compatible
#print axioms KT3.CI.CLPT.flip_smooth
#print axioms KT3.CI.CLPT.exists_rel_inv
#print axioms KT3.CI.CLPT.rel_left_unique
#print axioms KT3.CI.CLPT.relEquiv
#print axioms KT3.CI.CLPT.rel_apply
