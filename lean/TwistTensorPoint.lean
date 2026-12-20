import ResidueComplex
import ANNS.ChapterII.InternalHomUnit

/-! # Pointwise evaluation of the twist on a pure tensor

Evaluate the dual factor by the actual sheaf isomorphism. On the canonical
line every section is a single tensor, by the sheaf tensor–Hom equivalence
and evaluation on the unit. This avoids a choice of a local volume form.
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

namespace KT3.DolbeaultExt
noncomputable section
variable {X : TopCat.{0}} {AX : Atlas X} {n : ℕ} {U : Opens X} {x : X}
    {M : Serre.Coefficients AX} {E : HolBundle.Object AX 1} 
    (b : AX.Pure n) (e : M ≅ E.sheaf)


def dualValue (l : sec (InternalHom.dual M) U) (y : U) : Module.Dual ℂ (E.V y.val) :=
  (dualPresentation E).predicate.ev ((Serre.dualSheaf e).hom.val.app (op U) l) y

theorem dualValue_apply (l : sec (InternalHom.dual M) U) (s : sec M U) (y : U) :
    dualValue e l y (E.data.predicate.ev (e.hom.val.app (op U) s) y) =
      GeometricDescent.atPoint AX.functions y (InternalHom.eval l le_rfl s) := by
  let a := (Serre.dualSheaf e).hom.val.app (op U) l
  have he : (Dual.iso E.data).hom.val.app (op U) a =
      (InternalHom.dualMap e.inv).val.app (op U) l :=
    (localIso (Dual.iso E.data) U).apply_symm_apply _
  have hs : e.inv.val.app (op U) (e.hom.val.app (op U) s) = s :=
    (localIso e U).symm_apply_apply _
  have hz := Dual.iso_apply E.data a le_rfl (e.hom.val.app (op U) s) y
  rw [he,InternalHom.dualMap_apply] at hz
  exact hz.symm.trans (congrArg (fun t : sec M U =>
    GeometricDescent.atPoint AX.functions y (InternalHom.eval l le_rfl t)) hs)

def topPoint (t : sec (Tangent.omega b n) U) (a : Chart X) (y : U) :=
  Tangent.readAt b n a y.val ((Tangent.forms b n).data.predicate.ev t y)

theorem encodeTwist_pure (t : sec (Tangent.omega b n) U) (l : sec (InternalHom.dual M) U)
    (a : (dualPresentation E).Display) (ha : x ∈ a.base) (hx : x ∈ U) :
    Form.point (encodeTwist b e U (pureTensor t l)) a x 0 =
      a.frame.read x (dualValue e l ⟨x,hx⟩) 0 • topPoint b t a.chart ⟨x,hx⟩ := by
  let B := Dual.bundle E.data
  let P := (Tangent.valued b n B).data
  let W := (Tangent.forms b n).data
  let T := (Tangent.omegaEncoding b n B)
  let u := (Serre.dualSheaf e).hom.val.app (op U) l
  have h : (Serre.twistSheaf b e).hom.val.app (op U) (pureTensor t l) =
      (Tensor.iso W B.data).hom.val.app (op U) (pureTensor t u) :=
    congrArg ((Tensor.iso W B.data).hom.val.app (op U))
      (pureTensor_second (Serre.dualSheaf e).hom t l)
  change Form.point (T.toForm U (P.fromSheaf U
    ((Serre.twistSheaf b e).hom.val.app (op U) (pureTensor t l)))) a x 0 = _
  rw [h,T.toForm_apply _ a ha hx]
  let y : U := ⟨x,hx⟩
  change Tangent.readAt b n a.chart x (a.extract x 0
    ((Tensor.bundle W B.data).data.predicate.ev
      ((Tensor.iso W B.data).hom.val.app (op U) (pureTensor t u)) y)) = _
  rw [Tensor.iso_pure,Display.extract_pure,map_smul]
  rfl

theorem canonical_pure (s : sec (canonical b) U) :
    ∃ (t : sec (Tangent.omega b n) U) (l : sec (InternalHom.dual (trivial AX)) U),
      s = pureTensor t l := by
  let R := AX.object.space.toRingedSpace
  let W := Tangent.omega b n
  let J := ((InternalHom.proposition_3_108_tensor (ResidueStalks.scalar_rank AX).finite).app W)
    ≪≫ InternalHom.unitIso W
  let l : sec (InternalHom.dual (trivial AX)) U :=
    (localIso (InternalHom.dualScalars R) U).symm (1 : AX.Ring U)
  let t := localIso J U s
  have he : InternalHom.eval l le_rfl (1 : AX.Ring U) = 1 :=
    (localIso (InternalHom.dualScalars R) U).apply_symm_apply (1 : AX.Ring U)
  refine ⟨t,l,(localIso J U).injective ?_⟩
  change t = InternalHom.atOpen
    (((InternalHom.pairing (trivial AX)).app W).val.app (op U) (pureTensor t l)) le_rfl (1 : AX.Ring U)
  rw [pairing_pure,InternalHom.rankOne_apply,he,one_smul]
  exact (Descent.Framing.resM_id t).symm

end
end KT3.DolbeaultExt
#print axioms KT3.DolbeaultExt.dualValue_apply
#print axioms KT3.DolbeaultExt.encodeTwist_pure
#print axioms KT3.DolbeaultExt.canonical_pure
