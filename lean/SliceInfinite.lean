import SliceOrder
import SliceFirst

/-! # The finite type systems and infinite type on the intermediate space -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i (r+1)} {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    {j k l : J} {p : Y}


open Descent Descent.Frame
open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder)
open AnalyticGeometry.Cartier.Pullback Opposite
variable {Z : TopCat.{0}} {B : Atlas Z} {a : A.object ⟶ B.object}
    {b : B.object ⟶ AX.object}
    {M : Modules.Mod AX.object.space.toRingedSpace}
    {s : Fin (r+1) → Frame.sec M ⊤}
    {W W' : Opens X} {z : Z}

variable (a : A.object ⟶ B.object) (b : B.object ⟶ AX.object)
    (he : ∀ y : Y, b.val.base (a.val.base y) = i.val.base y)

def Frames.along (E : Frames i M U) (he : ∀ y : Y, b.val.base (a.val.base y) = i.val.base y) :
    Frames a (FlatIdeal.pull b M) U where
  W j := FlatIdeal.pre b (E.W j)
  frame j := FlatIdeal.along b (E.frame j)
  sub j y hy := show b.val.base (a.val.base y) ∈ E.W j from (he y).symm ▸ E.sub j y hy
  unit j k y hj hk := by
    change b.val.base (a.val.base y) ∈ E.W j at hj
    change b.val.base (a.val.base y) ∈ E.W k at hk
    rw [ratio_along b (E.frame j) (E.frame k) hj hk,he y]
    rw [he y] at hj hk
    exact E.unit j k y hj hk

def alongHead (u : J → X → H (r+1)) : J → Z → H 1 :=
  fun j y => headCL r (u j (b.val.base y))

theorem Frames.OfType.along {E : Frames i M U} {l : ℕ} {u : J → X → H (r+1)}
    (h : E.OfType s l u) :
    (E.along a b he).OfType (pullFirst b s) l (alongHead b u) := by
  constructor
  · intro j y hy
    exact first_along b (z := a.val.base y) (e := E.frame j)
      (by rw [he y]; exact E.sub j y hy) (by rw [he y]; exact h.1 j y hy)
  intro j k y hj hk t
  have hj' : b.val.base (a.val.base y) ∈ E.W j := by rw [he y]; exact E.sub j y hj
  have hk' : b.val.base (a.val.base y) ∈ E.W k := by rw [he y]; exact E.sub k y hk
  have er := ratio_along b (E.frame j) (E.frame k) hj' hk'
  rw [he y] at er
  change IdealOrder a _ _ (fun z => ratio (FlatIdeal.along b (E.frame j))
    (FlatIdeal.along b (E.frame k)) (a.val.base y) * u k (b.val.base z) 0 - u j (b.val.base z) 0)
  rw [er]
  exact order_along he (h.2 j k y hj hk 0)

include he in
theorem HasType.along {l : ℕ} (h : HasType i s l) :
    HasType a (pullFirst b s) l := by
  obtain ⟨K,V,hc,E,u,hu⟩ := h
  exact ⟨K,V,hc,E.along a b he,alongHead b u,hu.along a b he⟩

include he in
theorem InfiniteType.along (h : InfiniteType i s) :
    InfiniteType a (pullFirst b s) :=
  fun l hl => (h l hl).along a b he

end
end KT3.CI
#print axioms KT3.CI.Frames.along
#print axioms KT3.CI.Frames.OfType.along
#print axioms KT3.CI.HasType.along
#print axioms KT3.CI.InfiniteType.along
