import KahlerOne
import TwistedWedge
import ANNS.ChapterIII.ChernRealPrimitive
import ANNS.ChapterIII.SmoothScalarConjugation

/-! # The parameter form supplied by Kähler conjugation

A holomorphic one-form on X is read as a harmonic (1,0)-form. We
conjugate with the same ANNS scalar Hodge symmetry as in Lemma 4.3
and use the canonical frame of the trivial line on each display of
the pole bundle. This produces the closed scalar form acting by wedge.
-/
open CategoryTheory TopologicalSpace
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Dolbeault Hodge
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open ANNS.NonnegativeCohomology
open AnalyticGeometry.Picard.Torus (dol)
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext AnalyticGeometry.Picard.Torus.complexOnO

namespace KT3.AntiParameter
noncomputable section
open CanonicalDual KahlerOne
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8400
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 245000

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n : ℕ} {b : A.Pure n}
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (B : HolBundle.Object A 1)

/-- Read a scalar Dolbeault form on the target line without its transition factor. -/
def scalar (u : (Forms A).Form ⊤ 0 1) : (dualPresentation B).BaseForm ⊤ where
  val j := Smooth.coeff (sameChart j.val) le_top u
  change j k _ _ h := by
    let a := sameChart j
    let c := sameChart k
    have e := congrFun (Form.change u (standard a) (standard c) le_top le_top h) 0
    rw [standard_form a c] at e
    exact e

variable [T2Space X] [CompactSpace X] (g : Fundamental.Metric b) (hg : g.Kahler)

def harmonicConjugate : HolOne b ≃ₗ⋆[ℂ] harmonic g (metric A) 0 1 :=
  ((DeRham.oneFormSections b).symm.trans (harmonicIso g (metric A) 1 0).symm).trans
    (conjugateScalar g hg 1 0)

def sectionMap : HolOne b →ₗ⋆[ℂ] (Forms A).Form ⊤ 0 1 :=
  (harmonic g (metric A) 0 1).subtype.comp (harmonicConjugate g hg).toLinearMap

theorem section_closed (u : HolOne b) :
    (Forms A).dbar ⊤ 0 1 (sectionMap g hg u) = 0 :=
  harmonic_closed g (metric A) 0 1 (harmonicConjugate g hg u)

theorem section_class (u : HolOne b) :
    conjugate g hg u = dol b (classOf _ (fun _ z => (Forms A).dbar_square z) 1
      ⟨sectionMap g hg u,section_closed g hg u⟩) := rfl

/-- The only parameter input is the complex-linear lift to holomorphic
one-forms on X. In particular, no closedness or linearity of their
conjugates is assumed. -/
def ofKahler (lift : V →ₗ[ℂ] HolOne b) : AntiParameter B V where
  form a := scalar B (sectionMap g hg (lift a))
  typed a j := Smooth.typed (sameChart j.val) le_top _
  closed a j := by
    let c := standard (sameChart j.val)
    exact congrArg (fun w : (Forms A).Form ⊤ 0 2 => w.val ⟨c,le_top⟩ 0)
      (section_closed g hg (lift a))
  add a c j := by
    change Smooth.coeff (sameChart j.val) le_top (sectionMap g hg (lift (a+c))) = _
    rw [map_add,map_add,map_add]
    rfl
  smul z a j := by
    change Smooth.coeff (sameChart j.val) le_top (sectionMap g hg (lift (z • a))) = _
    rw [map_smul,(sectionMap g hg).map_smulₛₗ,map_smul]
    rfl

end
end KT3.AntiParameter

#print axioms KT3.AntiParameter.section_closed
#print axioms KT3.AntiParameter.section_class
#print axioms KT3.AntiParameter.ofKahler
