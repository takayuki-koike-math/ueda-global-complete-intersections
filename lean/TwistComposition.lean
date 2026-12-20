import TwistExtends

/-! # Vanishing of composites after extension to Dolbeault forms -/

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
    {M L : Serre.Coefficients AX} {N : Serre.Coefficients A}
    {E T : HolBundle.Object AX 1} {F : HolBundle.Object A 1}
    {b : AX.Pure m} {c : A.Pure n} {i : A.object ⟶ AX.object}

    {e : M ≅ E.sheaf} {t : L ≅ T.sheaf} {u : N ≅ F.sheaf}
    {hf : A.Regular AX i.val.base} {hid : AX.Regular AX (𝟙 X)}
    {ι : Serre.twist b M ⟶ Serre.twist b L}
    {p : Serre.twist b L ⟶ ImageComparison.direct i (Serre.twist c N)}
    {I : FormMap (𝟙 X) b b E T} {R : FormMap i.val.base b c T F}
    (hI : FormMap.Extends (i := 𝟙 AX.object) I e t hid ι)
    (hR : FormMap.Extends (i := i) R t u hf p)
    (z : ι ≫ p = 0)

namespace FormMap.Extends

include hR z in
theorem kill_image (U : Opens X) (s : sec (Serre.twist b M) U) :
    R.onOpen 0 U (encodeTwist b t U (ι.val.app (op U) s)) = 0 := by
  have hz : p.val.app (op U) (ι.val.app (op U) s) =
      (0 : sec (Serre.twist c N) (pre i.val.base U)) :=
    congrArg (fun k : Serre.twist b M ⟶ ImageComparison.direct i (Serre.twist c N) =>
      k.val.app (op U) s) z
  refine (hR.onHolomorphic U (ι.val.app (op U) s)).trans ?_
  exact congrArg Subtype.val
    ((congrArg (twistKernel c u (pre i.val.base U)) hz).trans (map_zero _))

include hR z in
theorem kill_column {U : Opens X} (s : sec (Serre.twist b M) U)
    (j : (dualPresentation T).Display) (hj : j.base ≤ U)
    (d : (dualPresentation F).Display) (hd : d.base ≤ pre i.val.base j.base) :
    TopSlot.send (Display.along_substitution hf d j hd)
      ((encodeTwist c u (pre i.val.base j.base)
        (p.val.app (op j.base) (generator b t j))).val ⟨d,hd⟩ 0)
      0 ((encodeTwist b t U (ι.val.app (op U) s)).val ⟨j,hj⟩ 0) = 0 := by
  have h := hR 0 U (encodeTwist b t U (ι.val.app (op U) s)) j hj d hd
  rw [kill_image hR z] at h
  exact h.symm

include hI hR z in
theorem composite_column {U : Opens X} (v : (dualPresentation E).Form U m q)
    (a : (dualPresentation E).Display) (ha : a.base ≤ U)
    (j : (dualPresentation T).Display) (hj : j.base ≤ a.base) (dim : m = j.dim)
    (d : (dualPresentation F).Display) (hd : d.base ≤ pre i.val.base j.base) :
    (R.onOpen q U (I.onOpen q U v)).val
      ⟨d,hd.trans (BaseMap.mono i.val.base (hj.trans ha))⟩ 0 = 0 := by
  let g := Display.along_substitution (F := 𝟙 X) hid j a hj
  let f := Display.along_substitution hf d j hd
  let w := encodeTwist b t a.base (ι.val.app (op a.base) (generator b e a))
  let η := (encodeTwist c u (pre i.val.base j.base)
    (p.val.app (op j.base) (generator b t j))).val ⟨d,hd⟩ 0
  have hw : w.val ⟨j,hj⟩ 0 ∈ degree j.domain j.dim 0 :=
    dim ▸ Form.degree w j hj 0
  have hv : g.pullForm (unpack q (v.val ⟨a,ha⟩ 0)) ∈ degree j.domain 0 q :=
    g.pullForm_type (unpack_type _)
  refine (hR q U (I.onOpen q U v) j (hj.trans ha) d hd).trans ?_
  refine (congrArg (TopSlot.send f η q) (hI q U v a ha j hj)).trans ?_
  refine (send_wedge f η hv hw).trans ?_
  rw [show TopSlot.send f η 0 (w.val ⟨j,hj⟩ 0) = 0 from
    kill_column hR z (generator b e a) j hj d hd,mul_zero]

include hI hR z in
theorem composite (q : ℕ) (U : Opens X) (v : (dualPresentation E).Form U m q) :
    R.onOpen q U (I.onOpen q U v) = 0 := by
  apply Form.point_ext
  intro d y hy hu k
  obtain ⟨a₀,ha₀⟩ := (dualPresentation E).displays_cover (i.val.base y)
  obtain ⟨j₀,hj₀⟩ := (dualPresentation T).displays_cover (i.val.base y)
  let a := a₀.cut U
  let j := j₀.cut a.base
  have hj : i.val.base y ∈ j.base := ⟨hj₀,ha₀,hu⟩
  have hdim : m = j.dim := (b _).symm.trans (Atlas.dim_eq j.admitted (j.source hj))
  let W := pre i.val.base j.base
  let k' : (d.cut W).base ≤ pre i.val.base U :=
    (d.cut_in W).trans (BaseMap.mono i.val.base ((j₀.cut_in a.base).trans (a₀.cut_in U)))
  obtain rfl : k = 0 := Subsingleton.elim _ _
  rw [Form.point_zero,← Form.point_cut _ d W hy hj hu,Form.point_eq _ _ k' ⟨hy,hj⟩,Display.atPoint]
  rw [composite_column hI hR z v a (a₀.cut_in U) j (j₀.cut_in _) hdim (d.cut W) (d.cut_in W),
    map_zero]

end FormMap.Extends

/-- The single sheaf-level composite relation suffices in all bidegrees. -/
def Sequence.ofExtends (hI : FormMap.Extends (i := 𝟙 AX.object) I e t hid ι)
    (hR : FormMap.Extends (i := i) R t u hf p) (z : ι ≫ p = 0) :
    Sequence (b := b) (c := c) i e t u ι p where
  incl := I
  res := R
  incl_hol := hI.onHolomorphic
  res_hol := hR.onHolomorphic
  comp := FormMap.Extends.composite hI hR z

end
end KT3.DolbeaultExt
#print axioms KT3.DolbeaultExt.FormMap.Extends.composite
#print axioms KT3.DolbeaultExt.Sequence.ofExtends