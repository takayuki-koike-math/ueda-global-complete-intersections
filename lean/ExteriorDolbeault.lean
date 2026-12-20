import ExteriorPullback
import DolbeaultExt

/-! # Local division of a lifted Dolbeault representative

Use displays of both line bundles over one complex coordinate system. A
holomorphic function f is the inclusion coefficient. The only equation on
the pole representative is the original Dolbeault equation before division.
On f ≠ 0 its quotient by f is a real exterior primitive of the Serre product
when wedged on the right with a closed test representative.
-/
namespace KT3.SerreTube
open ANNS.ScalarExteriorProduct Step2Flat Filter Topology TopologicalSpace
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.Bidegree
open ANNS.ChapterIII.ComplexGeometry HolBundle Bidegree.WithFrame
open CategoryTheory KT3.CanonicalDual KT3.DolbeaultExt
open HolBundle.Presentation.Partners (evaluation)
open scoped ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1040000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6700

variable {X : TopCat.{0}} {A : Atlas X} {q : ℕ} {b : A.Pure (q+1+1)}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V B : Object A 1} {x : X} {S : Opens X} {z : E}

namespace DisplayRead

variable (D : DisplayRead V E x)

/-- The display of the dual ideal line over the base of the scalar display. -/
def poleDisplay (e : (dualPresentation B).Frame S) (h : D.a.val.base ≤ S) :
    (dualPresentation B).Inside ⊤ :=
  ⟨⟨D.a.val.chart,D.a.val.admitted,S,e,D.a.val.base,D.a.val.source,h⟩,le_top⟩

def equation (f : A.Ring S) := Atlas.extend f ∘ D.a.val.e.symm

/-- A real chart followed by a holomorphic display. -/
structure Chart (D : DisplayRead V E x) (z : E) where
  φ : E → H D.a.val.dim
  T : Set E
  openT : IsOpen T
  center : z ∈ T
  smooth : ContDiffOn ℝ ∞ φ T
  into : Set.MapsTo φ T D.a.val.domain
  value : φ z = D.a.val.e x
  linear : fderiv ℝ φ z = D.L.toContinuousLinearMap

namespace Chart
variable {D} (C : D.Chart z)

def numerator (e : (dualPresentation B).Frame S) (h : D.a.val.base ≤ S)
    (a : (dualPresentation B).Form ⊤ (q+1+1) q) :=
  pullLocal C.φ (2*(q+1)) (U := D.a.val.domain) (a.val (D.poleDisplay e h) 0)

def test (u : V.data.Form ⊤ 0 1) := pullLocal C.φ 1 (u.val D.a 0)

theorem test_at (u : V.data.Form ⊤ 0 1) : C.test u z = D.anti u := by
  rw [test,pullLocal_value _ _ _ C.linear,C.value,anti,
    Presentation.Form.point_eq _ _ D.a.property D.base]
  rfl

theorem test_closed (u : V.data.Form ⊤ 0 1) (hu : V.data.dbar ⊤ 0 1 u = 0)
    (hc : onForms D.a.val.domain .hol (u.val D.a 0) = 0) :
    extDeriv (C.test u) z = 0 := by
  have ha : onForms D.a.val.domain .anti (u.val D.a 0) = 0 :=
    congrArg (fun t : V.data.Form ⊤ 0 2 => t.val D.a 0) hu
  have hd : Bidegree.d (direction D.a.val.domain) (u.val D.a 0) = 0 :=
    (congrArg₂ (· + ·) hc ha).trans (zero_add _)
  rw [test,pullLocal_d _ _ (C.smooth.contDiffAt (C.openT.mem_nhds C.center))
    (C.into C.center),hd,pullLocal_value _ _ _ C.linear]
  ext v
  rw [readAlt_apply,map_zero,map_zero]
  rfl

theorem equation_at (f : A.Ring S) : D.equation f (C.φ z) = Atlas.extend f x := by
  rw [equation,C.value,Function.comp_apply,D.a.val.e.left_inv (D.a.val.source D.base)]

theorem equation_diff (f : A.Ring S) (h : D.a.val.base ≤ S) :
    DifferentiableAt ℂ (D.equation f) (C.φ z) := by
  rw [C.value]
  exact ((Atlas.good_iff D.a.val.admitted (D.a.val.source D.base)).mp
    (Atlas.extend_good f (h D.base))).differentiableAt

variable (I : FormMap (𝟙 X) b b V B) (e : (dualPresentation B).Frame S)
    (h : D.a.val.base ≤ S) (f : A.Ring S)

/-- The inclusion acts by multiplication by the defining equation in
the chosen pair of local frames, for every input W. -/
def Inclusion (D : DisplayRead V E x) (I : FormMap (𝟙 X) b b V B)
    (e : (dualPresentation B).Frame S) (h : D.a.val.base ≤ S) (f : A.Ring S) : Prop :=
  ∀ W : (dualPresentation V).Form ⊤ (q+1+1) (q+1),
    Presentation.Form.point (I.onOpen (q+1) ⊤ W) (D.poleDisplay e h).val x 0 =
      Atlas.extend f x • Presentation.Form.point W ((evaluation V.data).display D.a.val) x 0

variable (a : (dualPresentation B).Form ⊤ (q+1+1) q)
    (W : (dualPresentation V).Form ⊤ (q+1+1) (q+1))

include b in
theorem numerator_degree :
    a.val (D.poleDisplay e h) 0 ∈ forms (Scalar D.a.val.domain) D.a.val.dim D.a.val.dim q := by
  have ht : a.val (D.poleDisplay e h) 0 ∈
      forms (Scalar D.a.val.domain) D.a.val.dim (q+1+1) q :=
    Presentation.Form.degree a (D.poleDisplay e h).val (D.poleDisplay e h).property 0
  exact (congrArg (fun p => a.val (D.poleDisplay e h) 0 ∈
    forms (Scalar D.a.val.domain) D.a.val.dim p q) (D.dim b)).mpr ht

theorem numerator_d (hi : Inclusion D I e h f)
    (hw : I.onOpen (q+1) ⊤ W = (dualPresentation B).dbar ⊤ (q+1+1) q a) :
    extDeriv (C.numerator e h a) z = (D.equation f ∘ C.φ) z • D.dual W := by
  have he := hi W
  rw [hw, Presentation.Form.point_eq _ _ (D.poleDisplay e h).property D.base] at he
  rw [numerator, pullLocal_top _ (numerator_degree (b := b) e h a)
    (C.smooth.contDiffAt (C.openT.mem_nhds C.center)) (C.into C.center),
    pullLocal_value _ _ _ C.linear,C.value,Function.comp_apply,C.equation_at]
  change readAlt D.L (2*(q+1)+1) ((D.poleDisplay e h).val.atPoint x
    (((dualPresentation B).dbar ⊤ (q+1+1) q a).val (D.poleDisplay e h)) 0) = _
  rw [he,dual]
  ext v
  rw [readAlt_apply, map_smul, ContinuousAlternatingMap.smul_apply, readAlt_apply]

include b in
theorem numerator_top :
    ∃ t : Alg D.a.val.dim, ofType D.a.val.dim q t ∧
      C.numerator e h a z = readAlt D.L (2*(q+1)) t := by
  refine ⟨_,evaluate_type (numerator_degree (b := b) e h a) (C.into C.center),?_⟩
  exact pullLocal_value _ _ _ C.linear

theorem numerator_diff : DifferentiableAt ℝ (C.numerator e h a) z :=
  ((pullLocal_smooth (2*(q+1)) (U := D.a.val.domain) (a.val (D.poleDisplay e h) 0)
    C.openT C.smooth C.into).contDiffAt (C.openT.mem_nhds C.center)).differentiableAt (by simp)

theorem test_diff (u : V.data.Form ⊤ 0 1) : DifferentiableAt ℝ (C.test u) z :=
  ((pullLocal_smooth 1 (u.val D.a 0) C.openT C.smooth C.into).contDiffAt
    (C.openT.mem_nhds C.center)).differentiableAt (by simp)

theorem denominator_hol (hS : D.a.val.base ≤ S) :
    ∃ t : Alg D.a.val.dim, ofType 1 0 t ∧
      Step2Flat.dc (D.equation f ∘ C.φ) z = readAlt D.L 1 t :=
  pullLocal_hol D.L C.linear ((C.smooth.contDiffAt
    (C.openT.mem_nhds C.center)).differentiableAt (by simp)) (C.equation_diff f hS)

theorem denominator_diff (hS : D.a.val.base ≤ S) :
    DifferentiableAt ℝ (D.equation f ∘ C.φ) z :=
  ((C.equation_diff f hS).restrictScalars ℝ).comp z
    ((C.smooth.contDiffAt (C.openT.mem_nhds C.center)).differentiableAt (by simp))

/-- Division by a nonvanishing defining equation on the exterior. -/
theorem quotient_d [FiniteDimensional ℝ E] (hi : Inclusion D I e h f) (hn : Atlas.extend f x ≠ 0)
    (hw : I.onOpen (q+1) ⊤ W = (dualPresentation B).dbar ⊤ (q+1+1) q a) :
    extDeriv (fun y => (D.equation f (C.φ y))⁻¹ • C.numerator e h a y) z =
      D.dual W := by
  have hne : (D.equation f ∘ C.φ) z ≠ 0 := by rw [Function.comp_apply,C.equation_at]; exact hn
  obtain ⟨s,hs,es⟩ := C.denominator_hol f h
  obtain ⟨t,ht,et⟩ := C.numerator_top (b := b) e h a
  exact polar_differential (w := D.equation f ∘ C.φ)
    hne (C.denominator_diff f h) (C.numerator_diff e h a)
    (by rw [es,et]; exact readAlt_top D.L ht hs) (C.numerator_d I e h f a W hi hw)

/-- The primitive is given only by its local germ. No formula for either
the real derivative or its density is assumed here. -/
def localLift (hi : Inclusion D I e h f) (hn : Atlas.extend f x ≠ 0)
    (hw : I.onOpen (q+1) ⊤ W = (dualPresentation B).dbar ⊤ (q+1+1) q a)
    (u : V.data.Form ⊤ 0 1) (hu : V.data.dbar ⊤ 0 1 u = 0)
    (hc : onForms D.a.val.domain .hol (u.val D.a 0) = 0)
    {s : E → Form E (2*(q+1)+1)}
    (hs : s =ᶠ[𝓝 z] fun y =>
      wedge ((D.equation f (C.φ y))⁻¹ • C.numerator e h a y) (C.test u y)) :
    LocalLift D u W s z where
  f := D.equation f ∘ C.φ
  κ := C.numerator e h a
  β := C.test u
  regular := by rw [Function.comp_apply,C.equation_at]; exact hn
  df := C.denominator_diff f h
  dκ := C.numerator_diff e h a
  dβ := C.test_diff u
  hol := C.denominator_hol f h
  top := C.numerator_top (b := b) e h a
  test := C.test_at u
  closed := C.test_closed u hu hc
  lifted := C.numerator_d I e h f a W hi hw
  germ := hs

end Chart
end DisplayRead

end
end KT3.SerreTube
#print axioms KT3.SerreTube.DisplayRead.Chart.test_closed
#print axioms KT3.SerreTube.DisplayRead.Chart.numerator_d
#print axioms KT3.SerreTube.DisplayRead.Chart.quotient_d
#print axioms KT3.SerreTube.DisplayRead.Chart.localLift
