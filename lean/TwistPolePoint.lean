import TwistTensorPoint
import ExteriorReading

/-! # The coefficient of the actual inclusion on the dual factors

The reversed dual map evaluates on the section of the ideal before
inclusion. In the regular frame the same functional is evaluated on 1.
Normalization of the two frames makes the remaining factors cancel.
-/
open CategoryTheory TopologicalSpace Opposite Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent.Frame RankDescent
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection Bidegree.FiberHodge
open ComplexTangent Atlas
open scoped TensorProduct Classical Topology
open KT3.CanonicalDual KT3.StructureDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7800
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.SerreRestriction
open ANNS.ChapterIII.ComplexGeometry
open KT3.SerreTube KT3.DolbeaultExt KT3.ResidueStalks KT3.IdealSequence
noncomputable section
variable {X Y : TopCat.{0}} [SecondCountableTopology X]
    [T2Space X] {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} {hi : ClosedEmbedding.Presentation i}
    {U V : Opens X} {x : X}

omit [SecondCountableTopology X] [T2Space X] in
private theorem oneValue (y : U) :
    (line AX).data.predicate.ev ((iso AX).hom.val.app (op U) (1 : AX.Ring U)) y =
      (fun _ => 1) := by
  let s := (iso AX).hom.val.app (op U) (1 : AX.Ring U)
  have h : ProductBundle.coefficient AX U s = (1 : AX.Ring U) :=
    (localIso (iso AX) U).symm_apply_apply _
  funext i
  rw [show i = 0 from Subsingleton.elim _ _]
  exact (ProductBundle.coefficient_apply s y).symm.trans
    (congrArg (fun t : AX.Ring U => t.val y) h)

omit [SecondCountableTopology X] [T2Space X] in
private theorem evaluateFrame {E : HolBundle.Object AX 1} (e : (dualPresentation E).Frame V)
    (hx : x ∈ V) (l : Module.Dual ℂ (E.V x)) (s : E.V x) :
    l s = e.read x l 0 *
      (show Module.Dual ℂ (E.V x) from e.write x (Pi.single 0 1)) s := by
  have he : e.read x l = e.read x l 0 • (Pi.single 0 1) := by
    funext j
    rw [show j = 0 from Subsingleton.elim _ _]
    simp
  have hh := e.write_read hx l
  rw [he,map_smul] at hh
  exact congrArg (fun f : Module.Dual ℂ (E.V x) => f s) hh.symm

omit [SecondCountableTopology X] [T2Space X] in
private theorem scalarValue (c : (line AX).data.Inside ⊤) (hx : x ∈ c.val.base)
    (l : sec (InternalHom.dual (trivial AX)) U) (hx' : x ∈ U) :
    ((Partners.evaluation (line AX).data).display c.val).frame.read x
      (dualValue (iso AX) l ⟨x,hx'⟩) 0 * c.val.frame.read x (fun _ => 1) 0 =
      GeometricDescent.atPoint AX.functions ⟨x,hx'⟩ (InternalHom.eval l le_rfl (1 : AX.Ring U)) := by
  let e := (Partners.evaluation (line AX).data).frame c.val.frame
  let f := dualValue (iso AX) l ⟨x,hx'⟩
  have h := dualValue_apply (iso AX) l (1 : AX.Ring U) ⟨x,hx'⟩
  rw [oneValue] at h
  have hh := evaluateFrame (E := line AX) e (c.val.valid hx) f (fun _ => 1)
  have hu : (show Module.Dual ℂ ((line AX).V x) from e.write x (Pi.single 0 1)) (fun _ => 1) =
      c.val.frame.read x (fun _ => 1) 0 :=
    (Partners.evaluation (line AX).data).frame_write c.val.frame (c.val.valid hx) 0 _
  rw [hu] at hh
  exact hh.symm.trans h

namespace ReadingFrames
variable (F : ReadingFrames hi bx by' x)

private theorem onGenerator :
    (idealBundle hi bx by').data.predicate.ev
      ((idealIso hi bx by').hom.val.app (op F.c.val.base) (vec F.r F.h 1)) ⟨x,F.base⟩ =
        idealValue hi bx by' F.r (F.h F.base) := by
  let g := (idealIso hi bx by').hom
  have ht : vec F.r F.h 1 = resM F.h (vec F.r le_rfl 1) := by
    simpa only [map_one] using vec_res F.r le_rfl F.h 1
  have e : g.val.app (op F.c.val.base) (resM F.h (vec F.r le_rfl 1)) =
      resM F.h (g.val.app (op F.U) (vec F.r le_rfl 1)) :=
    PresheafOfModules.naturality_apply g.val (homOfLE F.h).op _
  rw [ht,e]
  rfl

abbrev included (l : sec (InternalHom.dual (trivial AX)) F.c.val.base) :
    sec (InternalHom.dual (sheaf i)) F.c.val.base :=
  (InternalHom.dualMap (M := sheaf i) (N := trivial AX) (defining i).sub.ι).val.app
    (op F.c.val.base) l

private theorem onIdeal (l : sec (InternalHom.dual (trivial AX)) F.c.val.base) :
    GeometricDescent.atPoint AX.functions ⟨x,F.base⟩
        (InternalHom.eval (F.included l) le_rfl (vec F.r F.h 1)) =
      Atlas.extend (eqn F.r) x * GeometricDescent.atPoint AX.functions ⟨x,F.base⟩
        (InternalHom.eval l le_rfl (1 : AX.Ring F.c.val.base)) := by
  let T := F.c.val.base
  let z : Descent.R AX.object.space.toRingedSpace T := (vec F.r F.h 1).val
  have hv : GeometricDescent.atPoint AX.functions ⟨x,F.base⟩ z = Atlas.extend (eqn F.r) x :=
    (congrArg (fun f : AX.Ring T => f.val ⟨x,F.base⟩) (eqn_res F.r F.h)).symm.trans
      (Atlas.extend_eq (eqn F.r) ⟨x,F.h F.base⟩).symm
  have he : InternalHom.eval (F.included l) le_rfl (vec F.r F.h 1) =
      z * InternalHom.eval l le_rfl (1 : AX.Ring T) := by
    change InternalHom.eval l le_rfl z = _
    have h : z • (1 : Descent.R AX.object.space.toRingedSpace T) = z := mul_one _
    exact (congrArg (InternalHom.eval l le_rfl) h.symm).trans
      (map_smul (InternalHom.eval l le_rfl) z (1 : Descent.R AX.object.space.toRingedSpace T))
  rw [he,map_mul,hv]

private theorem scalar_nonzero :
    F.c.val.frame.read x (fun _ => 1) 0 ≠ 0 := by
  intro h
  have he : F.c.val.frame.read x (fun _ => 1) = 0 := by
    funext i
    rw [show i = 0 from Subsingleton.elim _ _]
    exact h
  have hs := F.c.val.frame.write_read (F.c.val.valid F.base) (fun _ => 1)
  rw [he,map_zero] at hs
  exact zero_ne_one (congrFun hs 0)

theorem dual_inclusion (l : sec (InternalHom.dual (trivial AX)) F.c.val.base) :
    F.e.read x (dualValue (idealIso hi bx by') (F.included l) ⟨x,F.base⟩) 0 =
      Atlas.extend (eqn F.r) x *
        ((Partners.evaluation (line AX).data).display F.c.val).frame.read x
          (dualValue (iso AX) l ⟨x,F.base⟩) 0 := by
  have h := dualValue_apply (idealIso hi bx by') (F.included l)
    (vec F.r F.h 1) ⟨x,F.base⟩
  rw [F.onGenerator,F.onIdeal l,← scalarValue F.c F.base l F.base] at h
  have he := evaluateFrame (E := idealBundle hi bx by') F.e (F.h F.base)
    (dualValue (idealIso hi bx by') (F.included l) ⟨x,F.base⟩)
    (idealValue hi bx by' F.r (F.h F.base))
  rw [F.normalized x F.base] at he
  apply mul_right_cancel₀ F.scalar_nonzero
  rw [mul_assoc]
  exact he.symm.trans h

end ReadingFrames
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.ReadingFrames.dual_inclusion
