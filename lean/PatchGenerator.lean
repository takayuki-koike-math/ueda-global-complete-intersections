import VolumePoint
import PatchTensor

/-! # The regular and pole coefficients in an adjunction patch

Evaluation of the recovered dual frame on the ideal generator gives the
coefficient of the numerator. The scalar frame on the hypersurface
evaluates the dual of the structure sheaf on the unit section.
-/
open CategoryTheory TopologicalSpace Opposite Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent.Frame RankDescent
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection Bidegree.FiberHodge
open ComplexTangent Atlas
open scoped TensorProduct Classical Topology Manifold
open KT3.CanonicalDual KT3.StructureDual
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7800
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 220000


namespace KT3.ResidueStalks
open KT3.SerreTube KT3.DolbeaultExt KT3.SerreRestriction KT3.IdealSequence
noncomputable section
variable {X Y : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (P : Patch i bx by') {y : Y} (hy : i.val.base y ∈ P.U)
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    (L : E ≃L[ℝ] H (q+1+1)) (M : B ≃L[ℝ] H (q+1))


namespace Patch
open ScalarRestriction

theorem pole_read (l : sec (InternalHom.dual (sheaf i)) P.U) (z : P.U) :
    (P.poleFrame hi).read z.val (dualValue (idealIso hi bx by') l z) 0 =
      GeometricDescent.atPoint AX.functions z (InternalHom.eval l le_rfl (vec P.a le_rfl 1)) := by
  let F := recoveredFrame (bx := bx) (by' := by') hi P.a
  let B := Partners.evaluation (idealBundle hi bx by').data
  let v := dualValue (idealIso hi bx by') l z
  change (B.frame F).read z.val v 0 = _
  rw [B.frame_read F z.property, recoveredFrame_write (hi := hi) (bx := bx) (by' := by')
    P.a z.property]
  exact dualValue_apply (idealIso hi bx by') l (vec P.a le_rfl 1) z

theorem numerator_value (t : sec (Tangent.omega bx (q+1+1)) P.U)
    (l : sec (InternalHom.dual (sheaf i)) P.U) (z : P.U) :
    (Global.numerator hi P le_rfl (pureTensor t l)).val z =
      GeometricDescent.atPoint AX.functions z (InternalHom.eval l le_rfl (vec P.a le_rfl 1)) *
      GeometricDescent.atPoint AX.functions z (val P.ambient le_rfl t) := by
  let W := Tangent.omega bx (q+1+1)
  change GeometricDescent.atPoint AX.functions z (val P.ambient le_rfl
    (InternalHom.atOpen (((InternalHom.pairing (sheaf i)).app W).val.app (op P.U)
      (pureTensor t l)) le_rfl (vec P.a le_rfl 1))) = _
  rw [pairing_pure,InternalHom.rankOne_apply,Descent.Framing.resM_id]
  let a : Descent.R (InternalHom.space AX.functions) P.U := InternalHom.eval l le_rfl (vec P.a le_rfl 1)
  exact (congrArg (GeometricDescent.atPoint AX.functions z) (map_smul (val P.ambient le_rfl) a t)).trans
    (map_mul (GeometricDescent.atPoint AX.functions z) a (val P.ambient le_rfl t))

theorem numerator_point (s : sec (pole i bx) P.U) (z : P.U) :
    Form.point (encodeTwist bx (idealIso hi bx by') P.U s) (P.poleDisplay hi) z.val 0 =
      (Global.numerator hi P le_rfl s).val z • topWord (q+1+1) := by
  obtain ⟨t,l,rfl⟩ := pure_at_frame (rank_one hi bx by').finite P.ambient P.a s
  rw [encodeTwist_pure bx (idealIso hi bx by') t l (P.poleDisplay hi) z.property z.property,
    P.numerator_value hi t l z]
  change (P.poleFrame hi).read z.val (dualValue (idealIso hi bx by') l z) 0 •
    topPoint bx t ⟨_,bx.coord P.q⟩ z = _
  rw [P.pole_read hi l z,VolumeFrame.topPoint_eq bx P.sourceX t z,smul_smul]
  rfl

theorem numerator_one (z : P.U) :
    (Global.numerator hi P le_rfl (P.holGenerator hi)).val z = 1 := by
  have h := (P.numerator_point hi (P.holGenerator hi) z).symm.trans
    (generator_point bx (idealIso hi bx by') (P.poleDisplay hi) z.property 0)
  have e := congrArg (topCoeff (q+1+1)) h
  change topCoeff _ (_ • topWord (q+1+1)) = topCoeff _ (topWord (q+1+1)) at e
  rwa [map_smul,topCoeff_topWord,smul_eq_mul,mul_one] at e

abbrev scalarDualDisplay := (Partners.evaluation (line A).data).display P.alongScalar

omit [T2Space X] [SecondCountableTopology X] in
theorem scalar_read (l : sec (InternalHom.dual (trivial A)) (pre i.val.toShHom P.U))
    (z : pre i.val.toShHom P.U) :
    P.scalarDualDisplay.frame.read z.val (dualValue (iso A) l z) 0 =
      GeometricDescent.atPoint A.functions z
        (InternalHom.eval l le_rfl (1 : A.Ring (pre i.val.toShHom P.U))) := by
  let U : Opens Y := pre i.val.toShHom P.U
  let s := (iso A).hom.val.app (op U) (1 : A.Ring U)
  have h : ProductBundle.coefficient A U s = (1 : A.Ring U) :=
    (localIso (iso A) U).symm_apply_apply _
  let F := (ProductBundle.bundle A 1).localFrame ()
  have hv : F.write z.val (Pi.single 0 1) = (line A).data.predicate.ev s z := by
    have hx : z.val ∈ (ProductBundle.bundle A 1).U () := Set.mem_univ _
    unfold F
    rw [(ProductBundle.bundle A 1).write_localFrame (i := ()) hx,ProductBundle.write]
    funext j
    rw [show j = 0 from Subsingleton.elim _ _]
    change (Pi.single 0 1 : H 1) 0 = _
    rw [Pi.single_eq_same]
    exact ((ProductBundle.coefficient_apply s z).symm.trans
      (congrArg (fun t : A.Ring U => t.val z) h)).symm
  let B := Partners.evaluation (line A).data
  let v := dualValue (iso A) l z
  change (B.frame F).read z.val v 0 = _
  rw [B.frame_read F (Set.mem_univ _)]
  erw [hv]
  exact dualValue_apply (iso A) l (1 : A.Ring U) z

omit [T2Space X] [SecondCountableTopology X] in
theorem scalar_point (s : sec (canonical by') (pre i.val.toShHom P.U))
    (z : pre i.val.toShHom P.U) :
    Form.point (encodeTwist by' (iso A) (pre i.val.toShHom P.U) s) P.scalarDualDisplay z.val 0 =
      GeometricDescent.atPoint A.functions z (val P.tangential le_rfl s) • topWord (q+1) := by
  obtain ⟨t,l,rfl⟩ := canonical_pure by' s
  erw [encodeTwist_pure by' (iso A) t l P.scalarDualDisplay z.property z.property,
    P.scalar_read l z]
  let U : Opens Y := pre i.val.toShHom P.U
  let f := VolumeFrame.top by' (Iso.refl _) P.sourceY
  change _ • topPoint by' t ⟨_,by'.coord P.p⟩ z =
    GeometricDescent.atPoint A.functions z (val f le_rfl
      ((canonicalIso by').hom.val.app (op U) (pureTensor t l))) • topWord (q+1)
  erw [VolumeFrame.topPoint_eq by' P.sourceY t z,canonical_pure_apply,
    map_smul,smul_eq_mul,map_mul,smul_smul]

open KT3.LaurentFamily.Transverse (source target generatorImage)

variable [ConnectedSpace Y]

theorem image_point :
    Form.point (generatorImage hi (source hi (P.J hy L) (P.poleFrame hi) le_rfl))
      (target (P.D hy M)) y 0 =
    (Global.trace hi P le_rfl (P.holGenerator hi)).val ⟨y,hy⟩ • topWord (q+1) :=
  P.scalar_point ((Global.residue hi bx by').val.app (op P.U) (P.holGenerator hi)) ⟨y,hy⟩

end Patch
end
end KT3.ResidueStalks
#print axioms KT3.ResidueStalks.Patch.numerator_point
#print axioms KT3.ResidueStalks.Patch.numerator_one
#print axioms KT3.ResidueStalks.Patch.scalar_point
#print axioms KT3.ResidueStalks.Patch.image_point
