import DolbeaultPull
import ANNS.ChapterIII.RealPullDifferential

/-! # Intrinsic pullback of scalar forms in any bidegree -/
open CategoryTheory TopologicalSpace Opposite Set
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.Comparison.BaseMap
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 120000

namespace KT3.DolbeaultPull
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {p q : ℕ}
  {f : Y ⟶ X} {U T : Opens X}

/-- Keep the chart and use the global scalar frame. -/
def standard (a : (line AX).Display) : (line AX).Display where
  chart := a.chart
  admitted := a.admitted
  T := ⊤
  frame := (line AX).localFrame ()
  base := a.base
  source := a.source
  valid := le_top

def read (s : (line AX).Form U p q) (a : (line AX).Display) (x : X) : Bidegree.Alg a.dim :=
  Form.point s (standard a) x 0

theorem read_change (s : (line AX).Form U p q) (a b : (line AX).Display)
    {x : X} (ha : x ∈ a.base) (hb : x ∈ b.base) (hu : x ∈ U) :
    read s a x = Bidegree.back (Jacobian.hol (a.coords b) (a.e x)) (read s b x) := by
  rw [read,Form.point_change s (standard a) (standard b) ha hb hu,Fin.sum_univ_one]
  have he : (standard a).coefficient (standard b) 0 0 x = 1 := by
    have hx : x ∈ (line AX).U () := trivial
    change ((line AX).localFrame ()).read x
      (((line AX).localFrame ()).write x (Pi.single 0 1)) 0 = 1
    rw [(line AX).read_localFrame hx,(line AX).write_localFrame hx,(line AX).read_write hx]
    simp
  rw [he,one_smul]
  rfl

theorem read_ext {s t : (line AX).Form U p q}
    (h : ∀ (a : (line AX).Display) (x : X), x ∈ a.base → x ∈ U →
      read s a x = read t a x) : s = t := by
  apply Form.point_ext
  intro a x ha hu i
  rw [Form.point_change s a (standard a) ha ha hu,
    Form.point_change t a (standard a) ha ha hu,Fin.sum_univ_one,Fin.sum_univ_one]
  exact congrArg (fun v ↦ a.coefficient (standard a) i 0 x •
    Bidegree.back (Jacobian.hol (a.coords (standard a)) (a.e x)) v) (h a x ha hu)

/-- The holomorphic Jacobian acts on the holomorphic and antiholomorphic factors. -/
def Pulls (f : Y ⟶ X) (s : (line AX).Form U p q)
    {V : Opens Y} (t : (line A).Form V p q) : Prop :=
  ∀ (a : (line A).Display) (b : (line AX).Display) (y : Y),
    y ∈ a.base → f y ∈ b.base → y ∈ V →
    read t a y = Bidegree.back (Jacobian.hol (Display.along f a b) (a.e y)) (read s b (f y))

variable (hf : A.Regular AX f) (s : (line AX).Form U p q)
  (a : (line A).Display) (b : (line AX).Inside U)
  (e : MapsTo f a.base b.val.base)

def column : Column a.domain 1 := fun _ ↦ (Display.along_substitution hf a b.val e).pullForm
  (s.val ⟨standard b.val,b.property⟩ 0)

theorem column_type : Bidegree.WithFrame.Connection.TypedColumn p q (column hf s a b e) :=
  fun _ ↦ (Display.along_substitution hf a b.val e).pullForm_type
    (Form.degree s (standard b.val) b.property 0)

def localPull : (line A).Form a.base p q :=
  (standard a).assemble (column hf s a b e) (column_type hf s a b e)

theorem local_read {y : Y} (ha : y ∈ a.base) :
    read (localPull hf s a b e) a y =
      Bidegree.back (Jacobian.hol (Display.along f a b.val) (a.e y)) (read s b.val (f y)) := by
  rw [read,Form.point_eq _ (standard a) le_rfl ha, localPull,Display.assemble_column,
    read,Form.point_eq s (standard b.val) b.property (e ha)]
  refine ((Display.along_substitution hf a b.val e).pullForm_apply
    (s.val ⟨standard b.val,b.property⟩ 0) (a.to_domain ha)).trans ?_
  rw [Display.along_value a b.val f ha]
  rfl

theorem local_pulls : Pulls f s (localPull hf s a b e) := by
  intro c d y hc hd ha
  rw [read_change _ c a hc ha ha,local_read hf s a b e ha,
    Display.along_left hf c a d hc ha hd,
    Display.along_right hf a b.val d ha (e ha) hd,← back_mul,← back_mul,
    read_change s b.val d (e ha) hd (b.property (e ha))]

theorem local_derivative {y : Y} (ha : y ∈ a.base) :
    read ((line A).dbar _ p q (localPull hf s a b e)) a y =
      Bidegree.back (Jacobian.hol (Display.along f a b.val) (a.e y))
        (read ((line AX).dbar U p q s) b.val (f y)) := by
  refine Eq.trans ?_ (local_read hf ((line AX).dbar U p q s) a b e ha)
  rw [read, read, Form.point_eq _ (standard a) le_rfl ha, Form.point_eq _ (standard a) le_rfl ha]
  apply congrArg (evaluate a.domain (a.e y))
  rw [(line A).formula_145,localPull,localPull,Display.assemble_column,Display.assemble_column]
  exact ((Display.along_substitution hf a b.val e).formula_125 .anti _).symm

include hf in
theorem exists_pull : ∃ v : (line A).Form (pre f U) p q, Pulls f s v := by
  let J := {y : Y // y ∈ pre f U}
  let a (y : J) := ((line A).displays_cover y.val).choose
  let b (y : J) : (line AX).Inside U :=
    (PullForms.inside_of_mem (line AX) (show f y.val ∈ U from y.property)).choose
  let c (y : J) := (a y).cut (pre f (b y).val.base)
  let C (y : J) := (c y).base
  have hc : iSup C = pre f U := by
    apply le_antisymm
    · exact iSup_le (fun y ↦ ((a y).cut_in _).trans (BaseMap.mono f (b y).property))
    · intro y hy
      exact Opens.mem_iSup.mpr ⟨⟨y,hy⟩,((line A).displays_cover y).choose_spec,
        (PullForms.inside_of_mem (line AX) (show f y ∈ U from hy)).choose_spec⟩
  let w (y : J) := localPull hf s (c y) (b y) (PullForms.cut_maps f (a y) (b y))
  have hw (y : J) : Pulls f s (w y) := local_pulls _ _ _ _ _
  have he : Form.Agrees C w := by
    intro i j
    apply read_ext
    intro d x hx hu
    obtain ⟨b',hb⟩ := (line AX).displays_cover (f x)
    have hi := hw i d b' x hx hb hu.1
    have hj := hw j d b' x hx hb hu.2
    rw [read,read,Form.point_restrict _ (standard d) _ hx hu,Form.point_restrict _ (standard d) _ hx hu]
    exact hi.trans hj.symm
  obtain ⟨v,hv,_⟩ := Form.glue C w he
  refine ⟨(line A).restrictForm p q hc.ge v, ?_⟩
  intro d b' x hx hb hu
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (hc.ge hu)
  rw [read,Form.point_restrict _ (standard d) _ hx hu,
    ← Form.point_restrict v (standard d) (le_iSup C i) hx hi, hv]
  exact hw i d b' x hx hb hi

def pull (U : Opens X) (p q : ℕ) :
    (line AX).Form U p q →ₗ[ℂ] (line A).Form (pre f U) p q where
  toFun s := (exists_pull hf s).choose
  map_add' s t := by
    apply read_ext
    intro a y ha hy
    obtain ⟨b,hb⟩ := (line AX).displays_cover (f y)
    rw [(exists_pull hf (s+t)).choose_spec a b y ha hb hy]
    rw [read,read]
    rw [Form.point_add, Form.point_add, map_add]
    exact congrArg₂ (· + ·) ((exists_pull hf s).choose_spec a b y ha hb hy).symm
      ((exists_pull hf t).choose_spec a b y ha hb hy).symm
  map_smul' c s := by
    apply read_ext
    intro a y ha hy
    obtain ⟨b,hb⟩ := (line AX).displays_cover (f y)
    rw [(exists_pull hf (c • s)).choose_spec a b y ha hb hy]
    rw [read,read,Form.point_smul,Form.point_smul,map_smul,RingHom.id_apply]
    exact congrArg (c • ·) ((exists_pull hf s).choose_spec a b y ha hb hy).symm

theorem pull_at : Pulls f s (pull hf U p q s) := (exists_pull hf s).choose_spec

theorem pull_res (h : T ≤ U) :
    pull hf T p q ((line AX).restrictForm p q h s) =
      (line A).restrictForm p q (BaseMap.mono f h) (pull hf U p q s) := by
  apply read_ext
  intro a y ha hy
  obtain ⟨b,hb⟩ := (line AX).displays_cover (f y)
  rw [pull_at hf _ a b y ha hb hy,read,read,Form.point_restrict _ (standard b) h hb hy,
    Form.point_restrict _ (standard a) _ ha hy]
  exact (pull_at hf s a b y ha hb (BaseMap.mono f h hy)).symm

theorem pull_dbar :
    pull hf U p (q+1) ((line AX).dbar U p q s) =
      (line A).dbar (pre f U) p q (pull hf U p q s) := by
  apply read_ext
  intro d y hd hy
  obtain ⟨b,hb⟩ := PullForms.inside_of_mem (line AX) (show f y ∈ U from hy)
  let a := d.cut (pre f b.val.base)
  let e := PullForms.cut_maps f d b
  have ha : y ∈ a.base := ⟨hd,hb⟩
  have he : a.base ≤ pre f U := (d.cut_in _).trans (BaseMap.mono f b.property)
  have hl : (line A).restrictForm p q he (pull hf U p q s) = localPull hf s a b e := by
    apply read_ext
    intro c x hc hx
    rw [read,Form.point_restrict _ (standard c) _ hc hx]
    exact (pull_at hf s c b.val x hc (e hx) (he hx)).trans
      (local_pulls hf s a b e c b.val x hc (e hx) hx).symm
  rw [read_change _ d a hd ha hy,read_change ((line A).dbar _ _ _ _) d a hd ha hy]
  apply congrArg (Bidegree.back _)
  rw [pull_at hf _ a b.val y ha hb hy,read,read, ← Form.point_restrict _ (standard a) he ha ha,
    (line A).dbar_restrict, hl]
  exact (local_derivative hf s a b e ha).symm

def canonical : Pull f AX A where
  onOpen q U := pull hf U 0 q
  res _ {_ _} h s := pull_res hf s h
  comm _ _ s := pull_dbar hf s

end
end KT3.DolbeaultPull
#print axioms KT3.DolbeaultPull.canonical