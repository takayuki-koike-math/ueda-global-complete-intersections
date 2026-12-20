import KahlerRestriction
import DolbeaultPull

/-! # Pullback of conjugates of actual holomorphic cotangent sections

In degree (1,0) there are no Dolbeault boundaries. The harmonic
representative in the definition of scalar symmetry is thus the input
one-form itself. Naturality of the Hodge square follows on passing from
the conjugated form to its class.
-/

open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Dolbeault Hodge
open AnalyticGeometry.Picard.Torus (dol)
open ANNS.NonnegativeCohomology
open KT3.IdealSequence
attribute [local instance] OrderedCech.has_ext AnalyticGeometry.Picard.Torus.complexOnO
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.KahlerOne
noncomputable section

variable {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
  {n m : ℕ} {AX : Atlas X} {A : Atlas Y} {bx : AX.Pure n} {by' : A.Pure m}

/-- Conjugation of the actual scalar form. No Kähler metric is used here. -/
def antiForm (bx : AX.Pure n) (u : HolOne bx) : (Forms AX).Form ⊤ 0 1 :=
  (IsUnitaryFlat.scalarPartners AX).metricDual (metric AX) (cycle bx u).val

variable (gx : Fundamental.Metric bx) (hx : gx.Kahler)
  (gy : Fundamental.Metric by') (hy : gy.Kahler)

/-- A closed representative of the conjugate class. -/
def antiCycle (u : HolOne bx) : cycles ((Forms AX).dbar ⊤ 0) 1 :=
  let w := (harmonicIso gx (metric AX) 1 0).symm ((DeRham.oneFormSections bx).symm u)
  let v := conjugateScalar gx hx 1 0 w
  ⟨v.val, harmonic_closed gx (metric AX) 0 1 v⟩

theorem antiCycle_val (u : HolOne bx) : (antiCycle gx hx u).val = antiForm bx u := by
  let t := (DeRham.oneFormSections bx).symm u
  let w := (harmonicIso gx (metric AX) 1 0).symm t
  have hw : w.val = (cycle bx u).val :=
    congrArg (fun z ↦ (zeroEquiv ((Forms AX).dbar ⊤ 1)
      (fun _ v ↦ (Forms AX).dbar_square v) z).val)
      ((harmonicIso gx (metric AX) 1 0).apply_symm_apply t)
  exact congrArg (fun v ↦ (IsUnitaryFlat.scalarPartners AX).metricDual (metric AX) v) hw

theorem conjugate_class (u : HolOne bx) :
    conjugate gx hx u = dol bx
      (classOf ((Forms AX).dbar ⊤ 0) (fun _ v ↦ (Forms AX).dbar_square v) 1 (antiCycle gx hx u)) :=
  rfl


variable (i : A.object ⟶ AX.object) (res : HolOne bx →ₗ[ℂ] HolOne by')
  (P : DolbeaultPull.Pull (base i) AX A)

/-- Naturality only requires the pullback rule on actual forms and functions. -/
theorem compat (zero : P.OnFunctions (restriction i))
    (one : ∀ u, P.onOpen 1 ⊤ (antiForm bx u) = antiForm by' (res u)) (u : HolOne bx) :
    holLinear i (conjugate gx hx u) = conjugate gy hy (res u) := by
  refine (congrArg (holLinear i) (conjugate_class gx hx u)).trans ?_
  refine Eq.trans ?_ (conjugate_class gy hy (res u)).symm
  refine (DolbeaultPull.natural_one P bx by' (restriction i) zero
    (classOf ((Forms AX).dbar ⊤ 0) (fun _ v ↦ (Forms AX).dbar_square v) 1 (antiCycle gx hx u))).trans ?_
  apply congrArg (dol by')
  rw [DolbeaultPull.Pull.induced, cohomologyMap_classOf]
  apply congrArg (classOf _ _ 1)
  apply Subtype.ext
  change P.onOpen 1 ⊤ (antiCycle gx hx u).val = (antiCycle gy hy (res u)).val
  rw [antiCycle_val, antiCycle_val, one]

end
end KT3.KahlerOne

#print axioms KT3.KahlerOne.antiCycle_val
#print axioms KT3.KahlerOne.conjugate_class
#print axioms KT3.KahlerOne.compat