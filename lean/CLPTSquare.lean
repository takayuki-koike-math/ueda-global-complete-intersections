import CLPTDuo

/-! # The Dolbeault square under a scalar change of frame -/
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
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 65536
namespace KT3.CI.CLPT
noncomputable section
variable {X : TopCat.{0}} {AX : Atlas X} {E L : HolBundle.Object AX 1}
    {J : Type} {W : J → Opens X} {j k : J} {x : X}

variable (D : ∀ j, Duo E L (W j)) (g : J → X → ℂ) {n p : ℕ}
    {V : Type} [AddCommGroup V] [Module ℂ V] (α : AntiParameter L V) (a : V)

theorem column {u : (dualPresentation E).Form ⊤ n p}
    {v : (dualPresentation L).Form ⊤ n p} (h : Rel D g u v) (j : J)
    (hs : (D j).Smooth (g j)) :
    v.val ⟨(D j).right,le_top⟩ 0 =
      scalar _ ((D j).col hs) * u.val ⟨(D j).left,le_top⟩ 0 := by
  apply Bidegree.evaluate_ext
  intro z hz
  have hx := (D j).right.from_domain hz
  have e := h j _ hx
  rw [Form.point_eq _ (D j).right le_top hx,Form.point_eq _ (D j).left le_top hx] at e
  let B := D j
  change evaluate B.right.domain (B.c.e (B.c.e.symm z)) (v.val ⟨B.right,le_top⟩ 0) =
    g j (B.c.e.symm z) • evaluate B.right.domain (B.c.e (B.c.e.symm z)) (u.val ⟨B.left,le_top⟩ 0) at e
  rw [B.c.e.right_inv hz.1] at e
  change _ = evaluate B.left.domain z (scalar _ (B.col hs) * u.val ⟨B.left,le_top⟩ 0)
  rw [wedge_eval,scalar_eval,smul_mul_assoc,one_mul]
  exact e.trans (congrArg (fun c : ℂ => c • evaluate B.left.domain z (u.val ⟨B.left,le_top⟩ 0))
    (ofSmooth_eq _ hs hz).eq_of_nhds).symm

def Derivative (sm : ∀ j, (D j).Smooth (g j)) : Prop :=
  ∀ j, onForms (D j).right.domain .anti (scalar _ ((D j).col (sm j))) =
    (show Local (D j).left.domain from (α.form a).val ⟨(D j).right,le_top⟩) * scalar _ ((D j).col (sm j))

theorem differential {sm : ∀ j, (D j).Smooth (g j)}
    (hd : Derivative D g α a sm) {u : (dualPresentation E).Form ⊤ n p}
    {v : (dualPresentation L).Form ⊤ n p} (h : Rel D g u v) :
    Rel D g ((dualPresentation E).dbar ⊤ n p u)
      ((dualPresentation L).dbar ⊤ n p v - α.wedge n p a v) := by
  intro j x hx
  let B := D j
  let f := scalar B.left.domain (B.col (sm j))
  let b : Local B.left.domain := (α.form a).val ⟨B.right,le_top⟩
  let v' : Local B.left.domain := v.val ⟨B.right,le_top⟩ 0
  let u' : Local B.left.domain := u.val ⟨B.left,le_top⟩ 0
  have hl : onForms B.left.domain .anti v' - b * v' =
      f * onForms B.left.domain .anti u' := by
    have he : v' = f * u' := column D g h j (sm j)
    have he' : onForms B.left.domain .anti f = b * f := hd j
    rw [he,partial_wedge .anti (scalar_degree (B.col (sm j))),he',mul_assoc]
    simp only [Nat.zero_add,pow_zero,one_smul,add_sub_cancel_left]
    rfl
  rw [Form.point_eq _ (D j).right le_top hx,Form.point_eq _ (D j).left le_top hx]
  change evaluate B.left.domain (B.c.e x) (onForms B.left.domain .anti v' - b * v') = _
  rw [hl,wedge_eval]
  unfold f
  rw [scalar_eval,B.col_eq _ hx,smul_mul_assoc,one_mul]
  rfl

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.column
#print axioms KT3.CI.CLPT.differential
