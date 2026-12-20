import StructureDual
import PolarCenter
import KahlerPullback

/-! # The test one-form at the central fiber of the tube -/

open CategoryTheory TopologicalSpace
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open Bidegree ComplexTangent
open KT3.KahlerOne KT3.DolbeaultPull
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 320000
set_option synthInstance.maxHeartbeats 160000

namespace KT3.SerreTube.DisplayRead
noncomputable section

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {m n : ℕ}
    (i : A.object ⟶ AX.object) {bx : AX.Pure m} {by' : A.Pure n}
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {x : X} {y : Y}

def scalarFrame (D : DisplayRead (StructureDual.line AX) E x) : DisplayRead (StructureDual.line AX) E x :=
  ⟨⟨standard D.a.val,le_top⟩, D.base, D.L⟩

variable (D : DisplayRead (StructureDual.line A) B y) (J : DisplayRead (StructureDual.line AX) E (i.val.base y))

def tangent : B →L[ℝ] E :=
  J.L.symm.toContinuousLinearMap.comp
    (((fderiv ℂ (Display.along i.val.base D.a.val J.a.val) (D.a.val.e y)).restrictScalars ℝ).comp
      D.L.toContinuousLinearMap)

theorem tangent_apply (v : B) :
    J.L (tangent i D J v) =
      fderiv ℂ (Display.along i.val.base D.a.val J.a.val) (D.a.val.e y) (D.L v) :=
  J.L.apply_symm_apply _

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]

omit [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] in
theorem test_restrict (bx : AX.Pure m) (by' : A.Pure n) (u : HolOne bx) :
    (J.scalarFrame.anti (antiForm bx u)).compContinuousLinearMap (tangent i D J) =
      D.scalarFrame.anti (antiForm by' (KahlerOne.sections i bx by' u)) := by
  have h : DolbeaultPull.read (antiForm by' (KahlerOne.sections i bx by' u)) D.a.val y =
      back (Jacobian.hol (Display.along i.val.base D.a.val J.a.val) (D.a.val.e y))
        (DolbeaultPull.read (antiForm bx u) J.a.val (i.val.base y)) := by
    rw [antiForm,antiForm,conjugate_read _ D.a.val D.base (by trivial),
      conjugate_read _ J.a.val J.base (by trivial),back_bar,
      KahlerOne.sections_pull i bx by' u D.a.val J.a.val y D.base J.base (by trivial)]
    rfl
  change (readAlt J.L 1 (DolbeaultPull.read (antiForm bx u) J.a.val (i.val.base y))).compContinuousLinearMap
    (tangent i D J) =
    readAlt D.L 1 (DolbeaultPull.read (antiForm by' (KahlerOne.sections i bx by' u)) D.a.val y)
  rw [h]
  ext w
  simp only [readAlt,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def,Jacobian.hol,← Frame.realize_pull]
  exact congrArg _ (funext fun j => tangent_apply i D J (w j))

omit [CompactSpace X] [T2Space X] in
theorem test_cycle (bx : AX.Pure m) (by' : A.Pure n) (u : HolOne bx)
    (gy : Fundamental.Metric by') (hy : gy.Kahler) :
    (J.scalarFrame.anti (antiForm bx u)).compContinuousLinearMap (tangent i D J) =
      D.scalarFrame.anti (antiCycle gy hy (KahlerOne.sections i bx by' u)).val := by
  rw [antiCycle_val,test_restrict]

end
end KT3.SerreTube.DisplayRead
#print axioms KT3.SerreTube.DisplayRead.test_restrict
#print axioms KT3.SerreTube.DisplayRead.test_cycle
