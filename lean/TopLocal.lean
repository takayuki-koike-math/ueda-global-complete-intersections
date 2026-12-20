import TwistSend
import TopChange

/-! # Extension across all charts over a fixed coordinate frame on the source -/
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

open ANNS.ChapterII.Ringed Descent.Frame
namespace KT3.DolbeaultExt
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {m n q : ℕ}
  {f : Y ⟶ X} {U V : Opens X} {b : AX.Pure m} {c : A.Pure n}
  {E : HolBundle.Object AX 1} {F : HolBundle.Object A 1}
  {M : Serre.Coefficients AX} {N : Serre.Coefficients A}
  {i : A.object ⟶ AX.object}
  (b : AX.Pure m) (c : A.Pure n) (e : M ≅ E.sheaf) (u : N ≅ F.sheaf)
  (hf : A.Regular AX i.val.base)
  (L : Serre.twist b M ⟶ (Modules.direct i.val.toShHom).obj (Serre.twist c N))
namespace Extension

variable (v : (dualPresentation E).Form U m q) (a : (dualPresentation E).Display) (ha : a.base ≤ U)

def image (a : (dualPresentation E).Display) : (dualPresentation F).Form (pre i.val.base a.base) n 0 :=
  encodeTwist c u _ (L.val.app (op a.base) (generator b e a))

def chart : (dualPresentation F).Form (pre i.val.base a.base) n q := by
  let β := unpack q (v.val ⟨a,ha⟩ 0)
  let w := image b c e u L a
  refine ⟨fun d => front (pull (Display.along_substitution hf d.val a d.property) β)
    (w.val d),?_,?_⟩
  · intro d' d k l h
    change front (pull (Display.along_substitution hf d' a k) β) (w.val ⟨d',k⟩) =
      d'.transform d h (front (pull (Display.along_substitution hf d a l) β) (w.val ⟨d,l⟩))
    rw [change_front,Form.change w d' d k l h,pull_left hf d' d a k l h]
  · intro d k j
    exact send_degree (Display.along_substitution hf d a k) (q := q)
      (Form.degree w d k j) (v.val ⟨a,ha⟩ 0)

theorem chart_at (d : (dualPresentation F).Display) (k : d.base ≤ pre i.val.base a.base) :
    (chart b c e u hf L v a ha).val ⟨d,k⟩ 0 =
    TopSlot.send (Display.along_substitution hf d a k) ((image b c e u L a).val ⟨d,k⟩ 0)
      q (v.val ⟨a,ha⟩ 0) := rfl

theorem at_section (s : sec (Serre.twist b M) U)
    (d : (dualPresentation F).Display) (k : d.base ≤ pre i.val.base a.base) :
    (encodeTwist c u (pre i.val.base U) (L.val.app (op U) s)).val
      ⟨d,k.trans (BaseMap.mono i.val.base ha)⟩ 0 =
    TopSlot.send (Display.along_substitution hf d a k) ((image b c e u L a).val ⟨d,k⟩ 0)
      0 ((encodeTwist b e U s).val ⟨a,ha⟩ 0) := by
  have h := send_section b c e u hf L a d k (resM ha s)
  have hr : L.val.app (op a.base) (resM ha s) =
      resM (M := Serre.twist c N) (BaseMap.mono i.val.base ha) (L.val.app (op U) s) :=
    PresheafOfModules.naturality_apply L.val (homOfLE ha).op s
  rw [hr,encodeTwist_res,encodeTwist_res] at h
  exact h

theorem shrink (a' : (dualPresentation E).Display) (h : a'.base ≤ a.base) :
    (dualPresentation F).restrictForm n q (BaseMap.mono i.val.base h) (chart b c e u hf L v a ha) =
      chart b c e u hf L v a' (h.trans ha) := by
  apply Form.ext
  intro d k j
  rw [Subsingleton.elim j 0]
  let l := k.trans (BaseMap.mono i.val.base h)
  change (chart b c e u hf L v a ha).val ⟨d,l⟩ 0 = _
  rw [chart_at,chart_at]
  apply evaluate_ext
  intro z hz
  have hx : i.val.base (d.e.symm z) ∈ a'.base := k (d.from_domain hz)
  have hd : m = a.dim := (b _).symm.trans (Atlas.dim_eq a.admitted (a.source (h hx)))
  have hd' : m = a'.dim := (b _).symm.trans (Atlas.dim_eq a'.admitted (a'.source hx))
  let g := encodeTwist b e a.base (generator b e a)
  let β := unpack q (v.val ⟨a,ha⟩ 0)
  have hv : v.val ⟨a,ha⟩ 0 ∈ degree a.domain a.dim q :=
    hd ▸ Form.degree v a ha 0
  have hv' : g.val ⟨a',h⟩ 0 ∈ degree a'.domain a'.dim 0 :=
    hd' ▸ Form.degree g a' h 0
  have he : v.val ⟨a,ha⟩ = front β (g.val ⟨a,le_rfl⟩) := by
    funext j
    rw [Subsingleton.elim j 0]
    change _ = β * (encodeTwist b e a.base (generator b e a)).val ⟨a,le_rfl⟩ 0
    rw [generator_column]
    exact (pack_unpack hv).symm
  have he' : v.val ⟨a',h.trans ha⟩ 0 =
      pull (a'.substitution a h) β * g.val ⟨a',h⟩ 0 := by
    rw [Form.change v a' a (h.trans ha) ha h,he,change_front,Form.change g a' a h le_rfl h]
    rfl
  have ht : pull (a'.substitution a h) β ∈ degree a'.domain 0 q :=
    (a'.substitution a h).pullForm_type (unpack_type _)
  have hm : (image b c e u L a).val ⟨d,l⟩ 0 =
      TopSlot.send (Display.along_substitution hf d a' k)
      ((image b c e u L a').val ⟨d,k⟩ 0) 0 (g.val ⟨a',h⟩ 0) :=
    at_section b c e u hf L a' h (generator b e a) d k
  rw [he',send_wedge _ _ ht hv',← hm,pull_right hf d a' a k l h]
  rfl

end Extension
end
end KT3.DolbeaultExt
#print axioms KT3.DolbeaultExt.Extension.at_section
#print axioms KT3.DolbeaultExt.Extension.shrink
