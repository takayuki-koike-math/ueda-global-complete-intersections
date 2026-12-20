import PatchRead

/-! # The ANNS canonical coordinate and the ordered top form

The single coordinate of the determinant presentation is the coefficient
of the ordered holomorphic blade. Reindexing the exterior power introduces
no extra scalar, including in dimension zero.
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


namespace KT3.ResidueStalks
open KT3.DolbeaultExt Positivity
noncomputable section
variable {X : TopCat.{0}} {AX : Atlas X} {n : ℕ}
    {U : Opens X} {p : X} (b : AX.Pure n)

namespace VolumeFrame

private theorem full_pack (n : ℕ) :
    Exterior.pack n n (exteriorPower.ιMulti ℂ n (Pi.basisFun ℂ (Fin n))) =
      fun _ => (1 : ℂ) := by
  funext i
  rw [Exterior.pack_apply,full_unique (Set.powersetCard.ofFinEmbEquiv.symm (Exterior.ordering n n i))]
  have he : (Matrix.of fun a b : Fin n =>
      (Pi.basisFun ℂ (Fin n) a) (fullIndex n b)) = 1 := by
    ext a b
    rw [Matrix.of_apply,Pi.basisFun_apply]
    change (Pi.single a (1 : ℂ) : H n) b = (1 : Matrix (Fin n) (Fin n) ℂ) a b
    simp [Pi.single_apply,Matrix.one_apply,eq_comm]
  rw [he,Matrix.det_one]

private theorem coordinate_scalar (v : H (n.choose n)) :
    fromCoordinates n n v = Coordinates.indexEquiv (Nat.choose_self n) v 0 • topWord n := by
  have h : ∀ {m : ℕ} (hm : m = 1) (u : H m),
      u = Coordinates.indexEquiv hm u 0 • (fun _ => (1 : ℂ) : H m) := by
    rintro _ rfl u
    funext j
    rw [show j = 0 from Subsingleton.elim _ _]
    exact (mul_one _).symm
  let c := Coordinates.indexEquiv (Nat.choose_self n) v 0
  calc
    _ = fromCoordinates n n (c • (fun _ => (1 : ℂ) : H (n.choose n))) :=
      congrArg _ (h (Nat.choose_self n) v)
    _ = _ := by
      rw [map_smul,← full_pack n,fromCoordinates,LinearMap.comp_apply,LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply,includeHol_pure,topWord_eq]
      rfl

private theorem reindex_symm {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {r s : ℕ} (C : Coordinates AX V r) (h : r = s) (z : X) (v : V z) :
    ((C.reindexIso h).val z).symm v = v := by
  subst s
  rfl

private theorem canonical_read (p : X) {x : X} (hx : x ∈ Tangent.window b p)
    (v : (Tangent.forms b n).V x) :
    (Tangent.canonical b).data.read p x
      (((Exterior.asExterior (Tangent.cotangent b).data).val x).symm v) =
    Coordinates.indexEquiv (Nat.choose_self n) ((Tangent.forms b n).data.read p x v) := by
  let C := Exterior.coordinates (Tangent.cotangent b).data n
  let h := Nat.choose_self n
  change (C.reindex h).object.data.read p x (((C.reindexIso h).val x).symm v) =
    Coordinates.indexEquiv h (C.object.data.read p x v)
  rw [(C.reindex h).read_eq (i := p) hx,C.read_eq (i := p) hx]
  exact congrArg (fun w => Coordinates.indexEquiv h (C.read p x w)) (reindex_symm C h x v)

theorem topPoint_eq (hp : U ≤ Tangent.window b p)
    (t : sec (Tangent.omega b n) U) (y : U) :
    topPoint b t ⟨n,b.coord p⟩ y =
      GeometricDescent.atPoint AX.functions y (val (top b (Iso.refl _) hp) le_rfl t) • topWord n := by
  let P := (Tangent.canonical b).data
  let Q := (Tangent.forms b n).data
  let e := Exterior.asExterior (Tangent.cotangent b).data
  let t' := (Tangent.canonicalIso b).inv.val.app (op U) t
  have hv : P.predicate.ev t' y = (e.val y.val).symm (Q.predicate.ev t y) :=
    Q.map_apply P (P.inverse Q e.val e.property) t y
  have hc : GeometricDescent.atPoint AX.functions y (val (top b (Iso.refl _) hp) le_rfl t) =
      P.read p y.val (P.predicate.ev t' y) 0 := rfl
  rw [hc,hv,canonical_read b p (hp y.property),topPoint,Tangent.readAt_standard b p
    (hp y.property),coordinate_scalar]

end VolumeFrame
end
end KT3.ResidueStalks
#print axioms KT3.ResidueStalks.VolumeFrame.topPoint_eq
