import CLPTTransport
import ANNS.ChapterIII.ColumnChart
import ANNS.ChapterIII.FormGluing
import ANNS.ChapterIII.SmoothFunctionAction

/-! # Two dual frames on the same chart and a scalar change of coordinates -/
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

structure Duo (E L : HolBundle.Object AX 1) (W : Opens X) where
  c : Chart X
  hc : AX.Admits c
  src : ∀ ⦃x : X⦄, x ∈ W → x ∈ c.e.source
  e : (dualPresentation E).Frame W
  l : (dualPresentation L).Frame W

namespace Duo
variable {O : Opens X} (D : Duo E L O)
def left : (dualPresentation E).Display := ⟨D.c,D.hc,O,D.e,O,D.src,le_rfl⟩
def right : (dualPresentation L).Display := ⟨D.c,D.hc,O,D.l,O,D.src,le_rfl⟩
def flip : Duo L E O := ⟨D.c,D.hc,D.src,D.l,D.e⟩
def Smooth (g : X → ℂ) := ContDiffOn ℝ ∞ (g ∘ D.left.e.symm) (D.left.domain : Set (ComplexTangent.H D.left.dim))
def col {g : X → ℂ} (h : D.Smooth g) : Scalar D.left.domain :=
  ofSmooth (g ∘ D.left.e.symm) h

theorem col_eq {g : X → ℂ} (h : D.Smooth g) (hx : x ∈ O) :
    (D.col h).val (D.c.e x) = g x :=
  ((ofSmooth_eq _ h (D.left.to_domain hx)).eq_of_nhds).trans
    (congrArg g (D.c.e.left_inv (D.src hx)))
end Duo

def Compatible (D : ∀ j, Duo E L (W j)) (g : J → X → ℂ) : Prop :=
  ∀ j k x, x ∈ W j → x ∈ W k →
    g j x * (D j).left.coefficient (D k).left 0 0 x =
      (D j).right.coefficient (D k).right 0 0 x * g k x

def Rel (D : ∀ j, Duo E L (W j)) (g : J → X → ℂ) {n p : ℕ}
    (u : (dualPresentation E).Form ⊤ n p) (v : (dualPresentation L).Form ⊤ n p) : Prop :=
  ∀ j x, x ∈ W j → Form.point v (D j).right x 0 = g j x • Form.point u (D j).left x 0

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.Duo.col_eq
