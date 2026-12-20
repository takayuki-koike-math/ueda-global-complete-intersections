import TopSlotPull
import DolbeaultExt
import HodgeCanonical

/-! # Chart changes in the extension from top forms to every Dolbeault degree -/

open CategoryTheory TopologicalSpace Opposite Set
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.Comparison.BaseMap
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection TopSlot
open KT3.CanonicalDual
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7500
set_option maxHeartbeats 490000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.DolbeaultExt
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {m n q : ℕ}
  {f : Y ⟶ X} {U V : Opens X} {b : AX.Pure m} {c : A.Pure n}
  {E : HolBundle.Object AX 1} {F : HolBundle.Object A 1}
  (hf : A.Regular AX f)

theorem pull_apply {r t : ℕ} {W : Opens (ComplexTangent.H r)} {Z : Opens (ComplexTangent.H t)} {g : ComplexTangent.H r → ComplexTangent.H t}
    (e : Substitution g W Z) (v : Local Z) : pull e v = e.pullForm v := rfl

theorem pull_right (d : (dualPresentation F).Display) (a' a : (dualPresentation E).Display)
    (k : MapsTo f d.base a'.base) (l : MapsTo f d.base a.base)
    (h : a'.base ≤ a.base) (v : Local a.domain) :
    pull (Display.along_substitution hf d a' k) (pull (a'.substitution a h) v) =
    pull (Display.along_substitution hf d a l) v := by
  apply evaluate_ext
  intro z hz
  obtain ⟨x,hx,rfl⟩ : ∃ x ∈ d.base, d.e x = z := ⟨_,d.from_domain hz,d.e.right_inv hz.1⟩
  have he : a'.coords a (a'.e (f x)) = a.e (f x) :=
    congrArg a.e (a'.e.left_inv (a'.source (k hx)))
  simp only [pull_apply]
  rw [ Substitution.pullForm_apply _ _ hz,
    Substitution.pullForm_apply (Display.along_substitution hf d a l) _ hz,
    Display.along_value d a' f hx,Display.along_value d a f hx,
    Substitution.pullForm_apply _ _ (a'.to_domain (k hx)),he,
    Display.along_right hf d a' a hx (k hx) (l hx),back_mul]

theorem pull_left (d' d : (dualPresentation F).Display) (a : (dualPresentation E).Display)
    (k : MapsTo f d'.base a.base) (l : MapsTo f d.base a.base)
    (h : d'.base ≤ d.base) (v : Local a.domain) :
    pull (d'.substitution d h) (pull (Display.along_substitution hf d a l) v) =
    pull (Display.along_substitution hf d' a k) v := by
  apply evaluate_ext
  intro z hz
  obtain ⟨x,hx,rfl⟩ : ∃ x ∈ d'.base, d'.e x = z := ⟨_,d'.from_domain hz,d'.e.right_inv hz.1⟩
  have he : d'.coords d (d'.e x) = d.e x := congrArg d.e (d'.e.left_inv (d'.source hx))
  simp only [pull_apply]
  rw [Substitution.pullForm_apply _ _ hz,
    Substitution.pullForm_apply (Display.along_substitution hf d' a k) _ hz,he,
    Substitution.pullForm_apply _ _ (d.to_domain (h hx)),
    Display.along_value d a f (h hx),Display.along_value d' a f hx,
    Display.along_left hf d' d a hx (h hx) (k hx),back_mul]

theorem change_front (a' a : (dualPresentation E).Display) (h : a'.base ≤ a.base)
    (v : Local a.domain) (w : Column a.domain 1) :
    a'.transform a h (front v w) = front (pull (a'.substitution a h) v) (a'.transform a h w) := by
  rw [Display.transition_eq,Display.transition_eq]
  exact (front_pull _ (a'.transitionMatrix a h) _ _).symm

end
end KT3.DolbeaultExt
#print axioms KT3.DolbeaultExt.pull_left
#print axioms KT3.DolbeaultExt.pull_right
