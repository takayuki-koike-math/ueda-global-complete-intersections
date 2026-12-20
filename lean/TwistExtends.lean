import TwistSend
import DolbeaultDivision

/-! # The local criterion for extension to forms of higher bidegrees -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection Bidegree.FiberHodge
open ComplexTangent Atlas
open scoped TensorProduct Classical Topology
open KT3.CanonicalDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.DolbeaultExt
noncomputable section


open OrderedCech.Comparison OrderedCech.Comparison.BaseMap TopSlot

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {m n q : ℕ}
    {M : Serre.Coefficients AX} {N : Serre.Coefficients A}
    {E : HolBundle.Object AX 1} {F : HolBundle.Object A 1}
    {b : AX.Pure m} {c : A.Pure n} {i : A.object ⟶ AX.object}

def FormMap.Extends (R : FormMap i.val.base b c E F)
    (e : M ≅ E.sheaf) (u : N ≅ F.sheaf) (hf : A.Regular AX i.val.base)
    (P : Serre.twist b M ⟶ (Modules.direct i.val.toShHom).obj (Serre.twist c N)) : Prop :=
  ∀ q U (v : (dualPresentation E).Form U m q)
    (a : (dualPresentation E).Display) (ha : a.base ≤ U)
    (d : (dualPresentation F).Display) (h : d.base ≤ pre i.val.base a.base),
    (R.onOpen q U v).val ⟨d,h.trans (BaseMap.mono i.val.base ha)⟩ 0 =
      TopSlot.send (Display.along_substitution hf d a h)
        ((encodeTwist c u (pre i.val.base a.base)
          (P.val.app (op a.base) (generator b e a))).val ⟨d,h⟩ 0)
        q (v.val ⟨a,ha⟩ 0)

theorem ext_on_displays {f : Y ⟶ X} {U : Opens X}
    (E : HolBundle.Object AX 1)
    {v w : (dualPresentation F).Form (pre f U) n q}
    (H : ∀ (a : (dualPresentation E).Display) (ha : a.base ≤ U)
      (d : (dualPresentation F).Display) (h : d.base ≤ pre f a.base),
      v.val ⟨d,h.trans (BaseMap.mono f ha)⟩ 0 = w.val ⟨d,h.trans (BaseMap.mono f ha)⟩ 0) :
    v = w := by
  apply Form.point_ext
  intro d y hd hy j
  obtain ⟨a₀,ha₀⟩ := (dualPresentation E).displays_cover (f y)
  let a := a₀.cut U
  have hy' : y ∈ pre f a.base := ⟨ha₀,hy⟩
  let k := (d.cut_in (pre f a.base)).trans (BaseMap.mono f (a₀.cut_in U))
  have hj : j = 0 := Subsingleton.elim _ _
  subst j
  rw [← Form.point_cut v d _ hd hy' hy,← Form.point_cut w d _ hd hy' hy,
    Form.point_eq _ _ k ⟨hd,hy'⟩,Form.point_eq _ _ k ⟨hd,hy'⟩]
  exact congrArg (Bidegree.evaluate _ (d.e y)) (H a (a₀.cut_in U) _ (d.cut_in _))

variable {R : FormMap i.val.base b c E F}
    {e : M ≅ E.sheaf} {u : N ≅ F.sheaf} {hf : A.Regular AX i.val.base}
    {P : Serre.twist b M ⟶ (Modules.direct i.val.toShHom).obj (Serre.twist c N)}

theorem FormMap.Extends.onHolomorphic (hR : FormMap.Extends (i := i) R e u hf P) :
    R.OnHolomorphic e u ((Underlying.forgetAb _).map P) := by
  intro U s
  apply ext_on_displays (f := i.val.base) (U := U) E
  intro a ha d h
  let z : sec (Serre.twist b M) U := s
  have hp : resM (BaseMap.mono i.val.base ha)
      (M := Serre.twist c N) (P.val.app (op U) z) = P.val.app (op a.base) (resM ha z) :=
    (PresheafOfModules.naturality_apply P.val (homOfLE ha).op z).symm
  have ht : (encodeTwist c u (pre i.val.base a.base) (P.val.app (op a.base) (resM ha z))) =
      (dualPresentation F).restrictForm n 0 (BaseMap.mono i.val.base ha)
        (encodeTwist c u (pre i.val.base U) (P.val.app (op U) z)) :=
    (congrArg (encodeTwist c u _) hp.symm).trans (encodeTwist_res c u _ _)
  rw [hR]
  have he := send_section b c e u hf P a d h (resM ha z)
  rw [ht,encodeTwist_res b e ha z] at he
  exact he.symm

end
end KT3.DolbeaultExt
#print axioms KT3.DolbeaultExt.FormMap.Extends
#print axioms KT3.DolbeaultExt.FormMap.Extends.onHolomorphic