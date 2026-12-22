import CLPTSquare
import CLPTInverse

/-! # Global Dolbeault comparison from compatible smooth multipliers -/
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

variable (D : ∀ j, Duo E L (W j)) (cov : iSup W = ⊤) {g : J → X → ℂ}
    (h : Compatible D g) (ng : ∀ j x, x ∈ W j → g j x ≠ 0)
    (sm : ∀ j, (D j).Smooth (g j))
    {V : Type} [AddCommGroup V] [Module ℂ V] {α : AntiParameter L V} {a : V}

theorem rel_dbar (hd : Derivative D g α a sm) {n p : ℕ} (u : (dualPresentation E).Form ⊤ n p) :
    relEquiv D cov h ng sm n (p+1) ((dualPresentation E).dbar ⊤ n p u) =
    (dualPresentation L).dbar ⊤ n p (relEquiv D cov h ng sm n p u) -
      α.wedge n p a (relEquiv D cov h ng sm n p u) := by
  apply right_ext D cov
  intro j x hx
  exact (rel_apply D cov h ng sm _ j x hx).trans
    (differential D g α a hd (rel_apply D cov h ng sm u) j x hx).symm

include cov h ng in
theorem transport_of_duo (hd : Derivative D g α a sm) (q : ℕ) :
    Transport E α q a := by
  let f := relEquiv D cov h ng sm (q+1+1)
  refine ⟨f q,f (q+1),f (q+2),?_,rel_dbar D cov h ng sm hd,rel_dbar D cov h ng sm hd⟩
  apply right_ext D cov
  intro j x hx
  have he := rel_apply D cov h ng sm (0 : TopForm E q (q+2)) j x hx
  rw [Form.point_zero,smul_zero] at he
  rw [Form.point_zero]
  exact he

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.rel_dbar
#print axioms KT3.CI.CLPT.transport_of_duo
