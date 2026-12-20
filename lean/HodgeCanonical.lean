module

public import HodgePullNaturality
public import ANNS.ChapterIII.RealPullDifferential
public import ANNS.ChapterIII.AtlasMorphism

/-! # Intrinsic scalar pullback and naturality of Hodge conjugation

A morphism of complex manifolds gives pullback in every scalar bidegree.
In a chart this is the exterior algebra map associated to its holomorphic
Jacobian. Formula (125) makes it a morphism of Dolbeault complexes.
For compact Kähler manifolds this yields the commutative square on
holomorphic cotangent sections and first structure sheaf cohomology.
-/

@[expose] public section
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

namespace ANNS.ChapterIII.DolbeaultPull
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
end ANNS.ChapterIII.DolbeaultPull
#print axioms ANNS.ChapterIII.DolbeaultPull.canonical

open AnalyticGeometry.Picard (O)
open ANNS.ChapterIII.DolbeaultPull
attribute [local instance] OrderedCech.has_ext
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
set_option maxHeartbeats 400000

namespace ANNS.ChapterIII.KahlerConjugation
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {n m : ℕ}
   (i : A.object ⟶ AX.object)

abbrev base : Y ⟶ X := i.val.base

/-- The morphism of additive structure sheaves induced by a holomorphic map. -/
def restriction : O AX.object ⟶ (push (base i)).obj (O A.object) where
  hom := {
    app := fun U ↦ AddCommGrpCat.ofHom (i.val.c.app U).hom.toAddMonoidHom
    naturality := by
      intro U V f
      ext s
      exact ConcreteCategory.congr_hom (i.val.c.naturality f) s }

theorem read_function (U : Opens X) (s : (O AX.object).obj.obj (op U))
    (a : (Forms AX).Display) {x : X} (ha : x ∈ a.base) (hu : x ∈ U) :
    DolbeaultPull.read (encodeFunction (AX := AX) U s) a x =
      (show AX.functions.ring U from s).val ⟨x,hu⟩ • (1 : Bidegree.Alg a.dim) := by
  let u := (ProductBundle.lineIso AX).inv.val.app (op U) s
  have hl : ProductBundle.coefficient AX U u = s :=
    (ProductBundle.coefficient AX U).apply_symm_apply s
  have hc := ProductBundle.coefficient_apply (A := AX) u ⟨x,hu⟩
  rw [hl] at hc
  rw [DolbeaultPull.read,encodeFunction,(Forms AX).sectionKernel_eval _ (standard a) ha hu]
  change ((Forms AX).localFrame ()).read x _ 0 • _ = _
  rw [(Forms AX).read_localFrame (i := ()) (show x ∈ (Forms AX).U () from trivial),ProductBundle.read,hc]
  rfl

def actual : Pull (base i) AX A := canonical (f := base i) (Atlas.regular_of_morphism i)

theorem on_functions : (actual i).OnFunctions (restriction i) := by
  intro U s
  apply read_ext
  intro a y ha hy
  obtain ⟨b,hb⟩ := (Forms AX).displays_cover (base i y)
  have h := pull_at (f := base i) (Atlas.regular_of_morphism i)
    (encodeFunction (AX := AX) U s) a b y ha hb hy
  refine h.trans ?_
  rw [read_function U s b hb hy, map_smul, map_one, read_function _ _ a ha hy]
  congr 1
  exact (Atlas.pullback i U s ⟨y,hy⟩).symm

/-- Scalar Dolbeault comparison is natural for the actual pullback. -/
theorem natural_scalar [T2Space X] [T2Space Y] [SigmaCompactSpace X] [SigmaCompactSpace Y]
    (bx : AX.Pure n) (by' : A.Pure m) (q : ℕ)
    (z : Dolbeault.Dol (Forms AX) 0 q) :
    pullSheaf (base i) (restriction i) q (DolbeaultPull.scalar bx q z) =
      DolbeaultPull.scalar by' q ((actual i).induced q z) :=
  DolbeaultPull.natural (actual i) bx by' (restriction i) (on_functions i) q z

theorem conjugate_read {p q : ℕ} {U : Opens X} (v : (Forms AX).Form U p q)
    (a : (Forms AX).Display) {x : X} (ha : x ∈ a.base) (hu : x ∈ U) :
    DolbeaultPull.read ((IsUnitaryFlat.scalarPartners AX).metricDual (metric AX) v) a x =
      barAlg _ (DolbeaultPull.read v a x) := by
  let b := standard a
  let B := IsUnitaryFlat.scalarPartners AX
  have he : (B.display b).coefficient b 0 0 x = 1 := by
    change (B.frame b.frame).read x (b.frame.write x (Pi.single 0 1)) 0 = 1
    rw [B.frame_read b.frame (b.valid ha)]
    change ((Forms AX).localFrame ()).write x (Pi.single 0 1) 0 *
      ((Forms AX).localFrame ()).write x (Pi.single 0 1) 0 = 1
    rw [(Forms AX).write_localFrame (i := ()) (show x ∈ (Forms AX).U () from trivial)]
    simp [ProductBundle.write]
  have ho : (metric AX).form x (b.basisVector x 0) (b.basisVector x 0) = 1 := by
    rw [(IsUnitaryFlat.trivial AX 1).orthonormal () (show x ∈ (Forms AX).U () from trivial)]
    have h : x ∈ (Forms AX).U () := trivial
    change OneOne.h 1 ((Forms AX).read () x (((Forms AX).localFrame ()).write x (Pi.single 0 1)))
      ((Forms AX).read () x (((Forms AX).localFrame ()).write x (Pi.single 0 1))) = _
    rw [(Forms AX).write_localFrame h,(Forms AX).read_write h,OneOne.h_matrix,Matrix.one_mulVec]
    simp [dotProduct]
  have h := B.metricDual_frame (metric AX) v b ha hu 0
  rw [Form.point_change _ (B.display b) b ha ha hu,Fin.sum_univ_one,he,one_smul,
    Partners.lower,Fin.sum_univ_one,ho,one_smul] at h
  change Bidegree.back (Jacobian.hol (b.coords b) (b.e x)) _ = _ at h
  rw [b.coords_self ha,back_one] at h
  exact h

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
  {bx : AX.Pure n} {by' : A.Pure m}
  (gx : Fundamental.Metric bx) (hx : gx.Kahler)
  (gy : Fundamental.Metric by') (hy : gy.Kahler)
  (res : HolOne bx →ₗ[ℂ] HolOne by')

theorem compat_of_pull (h : ∀ u, Pulls (base i) (cycle bx u).val (cycle by' (res u)).val)
    (u : HolOne bx) :
    pullSheaf (base i) (restriction i) 1 (conjugate gx hx u) = conjugate gy hy (res u) := by
  refine compat gx hx gy hy (base i) (restriction i) res (actual i) (on_functions i) ?_ u
  intro v
  apply read_ext
  intro a y ha hy
  obtain ⟨b,hb⟩ := (Forms AX).displays_cover (base i y)
  refine (pull_at (f := base i) (Atlas.regular_of_morphism i) (antiForm bx v) a b y ha hb hy).trans ?_
  rw [antiForm,antiForm,conjugate_read _ b hb hy, conjugate_read _ a ha hy,
    back_bar, h v a b y ha hb hy]

/-- The pullback on holomorphic cotangent sections, through the kernel
of dbar in degree (1,0). -/
def sections (bx : AX.Pure n) (by' : A.Pure m) : HolOne bx →ₗ[ℂ] HolOne by' :=
  let hf := Atlas.regular_of_morphism i
  let t := ANNS.NonnegativeCohomology.cohomologyMap ((Forms AX).dbar ⊤ 1)
    (fun _ v ↦ (Forms AX).dbar_square v) ((Forms A).dbar ⊤ 1)
    (fun _ v ↦ (Forms A).dbar_square v)
    (pull (f := base i) hf ⊤ 1) (fun _ s ↦ pull_dbar (f := base i) hf s) 0
  (Hodge.DeRham.oneFormSections by').toLinearMap.comp
    (t.comp (Hodge.DeRham.oneFormSections bx).symm.toLinearMap)

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
theorem sections_pull (bx : AX.Pure n) (by' : A.Pure m) (u : HolOne bx) :
    Pulls (base i) (cycle bx u).val (cycle by' (sections i bx by' u)).val := by
  let hf := Atlas.regular_of_morphism i
  let t := ANNS.NonnegativeCohomology.cohomologyMap ((Forms AX).dbar ⊤ 1)
    (fun _ v ↦ (Forms AX).dbar_square v) ((Forms A).dbar ⊤ 1)
    (fun _ v ↦ (Forms A).dbar_square v)
    (pull (f := base i) hf ⊤ 1) (fun _ s ↦ pull_dbar (f := base i) hf s) 0
  change Pulls _ _ (cycle by' (Hodge.DeRham.oneFormSections by'
    (t ((Hodge.DeRham.oneFormSections bx).symm u)))).val
  rw [cycle,cycle,LinearEquiv.symm_apply_apply]
  exact pull_at (f := base i) hf (cycle bx u).val

/-- Canonical naturality of the Hodge conjugation isomorphism on one-forms. -/
theorem compat_sections (u : HolOne bx) :
    pullSheaf (base i) (restriction i) 1 (conjugate gx hx u) = conjugate gy hy (sections i bx by' u) :=
  compat_of_pull i gx hx gy hy (sections i bx by') (sections_pull i bx by') u

end
end ANNS.ChapterIII.KahlerConjugation

#print axioms ANNS.ChapterIII.KahlerConjugation.natural_scalar
#print axioms ANNS.ChapterIII.KahlerConjugation.compat_of_pull
#print axioms ANNS.ChapterIII.KahlerConjugation.compat_sections