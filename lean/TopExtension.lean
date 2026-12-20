import TopLocal
import TwistExtends

/-! # Extension of any linear morphism of twisted top sheaves along a holomorphic map -/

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

variable (v : (dualPresentation E).Form U m q)

theorem exists_section :
    ∃ w : (dualPresentation F).Form (pre i.val.base U) n q,
      ∀ (a : (dualPresentation E).Display) (ha : a.base ≤ U),
      (dualPresentation F).restrictForm n q (BaseMap.mono i.val.base ha) w = chart b c e u hf L v a ha := by
  let D := (dualPresentation E).Inside U
  let O : D → Opens Y := fun a => pre i.val.base a.val.base
  let s : ∀ a : D, (dualPresentation F).Form (O a) n q := fun a => chart b c e u hf L v a.val a.property
  have ha : Form.Agrees O s := by
    intro a a'
    let z := a.val.cut a'.val.base
    have h₁ : z.base ≤ a.val.base := inf_le_left
    have h₂ : z.base ≤ a'.val.base := inf_le_right
    exact (shrink b c e u hf L v a.val a.property z h₁).trans
      (shrink b c e u hf L v a'.val a'.property z h₂).symm
  have hcov : pre i.val.base U ≤ iSup O := by
    intro y hy
    obtain ⟨a,h⟩ := (dualPresentation E).displays_cover (i.val.base y)
    exact Opens.mem_iSup.mpr ⟨⟨a.cut U,a.cut_in U⟩,h,hy⟩
  obtain ⟨t,ht,_⟩ := Form.glue O s ha
  exact ⟨(dualPresentation F).restrictForm _ _ hcov t,fun a h => ht ⟨a,h⟩⟩

def extend : (dualPresentation F).Form (pre i.val.base U) n q :=
  (exists_section b c e u hf L v).choose

theorem formula (a : (dualPresentation E).Display) (ha : a.base ≤ U)
    (d : (dualPresentation F).Display) (k : d.base ≤ pre i.val.base a.base) :
    (extend b c e u hf L v).val ⟨d,k.trans (BaseMap.mono i.val.base ha)⟩ 0 =
    TopSlot.send (Display.along_substitution hf d a k) ((image b c e u L a).val ⟨d,k⟩ 0)
      q (v.val ⟨a,ha⟩ 0) := by
  exact (congrArg (fun w : (dualPresentation F).Form (pre i.val.base a.base) n q => w.val ⟨d,k⟩ 0)
    ((exists_section b c e u hf L v).choose_spec a ha)).trans
    (chart_at b c e u hf L v a ha d k)

def linear (q : ℕ) (U : Opens X) :
    (dualPresentation E).Form U m q →ₗ[ℂ] (dualPresentation F).Form (pre i.val.base U) n q where
  toFun := extend b c e u hf L
  map_add' v w := by
    apply ext_on_displays (f := i.val.base) (U := U) E
    intro a ha d k
    let l := k.trans (BaseMap.mono i.val.base ha)
    change _ = (extend b c e u hf L v).val ⟨d,l⟩ 0 + (extend b c e u hf L w).val ⟨d,l⟩ 0
    rw [formula b c e u hf L (v+w) a ha d k,formula b c e u hf L v a ha d k,
      formula b c e u hf L w a ha d k]
    exact map_add _ _ _
  map_smul' r v := by
    apply ext_on_displays (f := i.val.base) (U := U) E
    intro a ha d k
    change _ = r • (extend b c e u hf L v).val ⟨d,k.trans (BaseMap.mono i.val.base ha)⟩ 0
    rw [formula b c e u hf L (r • v) a ha d k,formula b c e u hf L v a ha d k]
    exact map_smul (TopSlot.send (Display.along_substitution hf d a k)
      ((image b c e u L a).val ⟨d,k⟩ 0) q) r (v.val ⟨a,ha⟩ 0)

theorem commutes :
    extend b c e u hf L ((dualPresentation E).dbar U m q v) =
      (dualPresentation F).dbar (pre i.val.base U) n q (extend b c e u hf L v) := by
  apply ext_on_displays (f := i.val.base) (U := U) E
  intro a ha d k
  rw [formula b c e u hf L _ a ha d k,(dualPresentation E).formula_145,(dualPresentation F).formula_145,formula b c e u hf L v a ha d k]
  have he : (dualPresentation F).dbar (pre i.val.base a.base) n 0 (image b c e u L a) = 0 :=
    encodeTwist_closed c u _
  have ht : onForms d.domain .anti ((image b c e u L a).val ⟨d,k⟩ 0) = 0 :=
    congrArg (fun w : (dualPresentation F).Form (pre i.val.base a.base) n 1 => w.val ⟨d,k⟩ 0) he
  apply evaluate_ext
  intro z hz
  have hx : i.val.base (d.e.symm z) ∈ a.base := k (d.from_domain hz)
  have hd : m = a.dim := (b _).symm.trans (Atlas.dim_eq a.admitted (a.source hx))
  have hv : v.val ⟨a,ha⟩ 0 ∈ degree a.domain a.dim q := hd ▸ Form.degree v a ha 0
  exact congrArg _ (send_dbar _ _ ht hv)

def morphism : FormMap i.val.base b c E F where
  onOpen := linear b c e u hf L
  res q V U h v := by
    apply ext_on_displays (f := i.val.base) (U := V) E
    intro a ha d k
    exact (formula b c e u hf L ((dualPresentation E).restrictForm m q h v) a ha d k).trans
      (formula b c e u hf L v a (ha.trans h) d k).symm
  comm _ _ v := commutes b c e u hf L v

theorem extends_map : FormMap.Extends (i := i) (morphism b c e u hf L) e u hf L :=
  fun _ _ v a ha d k => formula b c e u hf L v a ha d k

theorem unique {R : FormMap i.val.base b c E F}
    (hr : FormMap.Extends (i := i) R e u hf L) :
    R.onOpen q U v = (morphism b c e u hf L).onOpen q U v := by
  apply ext_on_displays (f := i.val.base) (U := U) E
  intro a ha d k
  exact (hr q U v a ha d k).trans (formula b c e u hf L v a ha d k).symm

end Extension
end
end KT3.DolbeaultExt
#print axioms KT3.DolbeaultExt.Extension.commutes
#print axioms KT3.DolbeaultExt.Extension.extends_map
#print axioms KT3.DolbeaultExt.Extension.unique
