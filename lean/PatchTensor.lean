import PatchRead

/-! # A pure tensor in the scalar and simple-pole trivializations

The right unit isomorphism evaluates on the scalar coordinate. The
tensor–Hom comparison evaluates on the chosen ideal generator.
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
open KT3.DolbeaultExt
noncomputable section
variable {X : TopCat.{0}} {AX : Atlas X} {n : ℕ}
    {U : Opens X} {p : X} (b : AX.Pure n)

section General
open AlgebraicGeometry Modules MonoidalCategory
variable {R : RingedSpace.{0}} {W I : Modules.Mod R} {T : Opens R}

private theorem unit_law (W : Modules.Mod R) :
    (Descent.Twist.adj R).unit.app _ ≫ (underlying R).map ((tensorUnit R).hom.app W) =
      (ρ_ ((underlying R).obj W)).hom := by
  let j := (ρ_ ((underlying R).obj W)).hom
  have h := (Descent.Twist.adj R).unit.naturality j
  rw [Functor.comp_map,Functor.id_map] at h
  change (Descent.Twist.adj R).unit.app _ ≫ (underlying R).map
    ((sheafify R).map j ≫ (Descent.Twist.adj R).counit.app W) = _
  rw [Functor.map_comp,← Category.assoc]
  refine (congrArg (· ≫ (underlying R).map ((Descent.Twist.adj R).counit.app W)) h.symm).trans ?_
  rw [Category.assoc,(Descent.Twist.adj R).right_triangle_components W]
  exact Category.comp_id _

theorem tensor_unit_pure (s : sec W T) (c : Descent.R R T) :
    ((tensorUnit R).hom.app W).val.app (op T)
      (pureTensor (N := InternalHom.scalars R) s c) = c • s :=
  congrArg (fun f => f.app (op T) (s ⊗ₜ[Descent.R R T] c)) (unit_law W)

theorem frame_dual (r : Descent.Frame I T) :
    ∃ l : sec (InternalHom.dual I) T, InternalHom.eval l le_rfl (vec r le_rfl 1) = 1 := by
  let e := PoleFrame.one r
  let l := e.dual.basis le_rfl 0
  refine ⟨l,?_⟩
  have he := e.dual_coord le_rfl l 0
  rw [PoleFrame.one_basis] at he
  rw [← he]
  change e.dual.coord le_rfl ((e.dual.coord le_rfl).symm (Pi.single 0 1)) 0 = 1
  rw [LinearEquiv.apply_symm_apply,Pi.single_eq_same]

theorem pure_at_frame (hI : FiniteLocallyFree I) (w : Descent.Frame W T)
    (r : Descent.Frame I T) (s : sec (PoleFrame.bundle W I) T) :
    ∃ (t : sec W T) (l : sec (InternalHom.dual I) T), s = pureTensor t l := by
  let t := InternalHom.atOpen ((PoleFrame.comparison hI W).hom.val.app (op T) s)
    le_rfl (vec r le_rfl 1)
  obtain ⟨l,hl⟩ := frame_dual r
  refine ⟨t,l,?_⟩
  apply (Descent.Framing.coord (PoleFrame.simple hI w r) le_rfl).injective
  change val (PoleFrame.simple hI w r) le_rfl s = val (PoleFrame.simple hI w r) le_rfl _
  rw [PoleFrame.val_simple,PoleFrame.val_simple]
  change val w le_rfl t = val w le_rfl
    (InternalHom.atOpen (((InternalHom.pairing I).app W).val.app (op T)
      (pureTensor t l)) le_rfl (vec r le_rfl 1))
  rw [pairing_pure,InternalHom.rankOne_apply,hl,one_smul,Descent.Framing.resM_id]

end General

theorem canonical_pure_apply (t : sec (Tangent.omega b n) U)
    (l : sec (InternalHom.dual (trivial AX)) U) :
    (canonicalIso b).hom.val.app (op U) (pureTensor t l) =
      InternalHom.eval l le_rfl (1 : AX.Ring U) • t := by
  let R := AX.object.space.toRingedSpace
  let W := Tangent.omega b n
  exact (congrArg (((Modules.tensorUnit R).hom.app W).val.app (op U))
    (pureTensor_second (InternalHom.dualScalars R).hom t l)).trans
    (tensor_unit_pure t (InternalHom.eval l le_rfl (1 : AX.Ring U)))

end
end KT3.ResidueStalks
#print axioms KT3.ResidueStalks.canonical_pure_apply
#print axioms KT3.ResidueStalks.pure_at_frame
