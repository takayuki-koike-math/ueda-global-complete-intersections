import IdealSequence
import ANNS.ChapterIII.SpaceVanishingIdeal

/-! # The kernel of restriction to a submanifold is its vanishing ideal. -/

open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000



open Opposite CategoryTheory.Limits AlgebraicGeometry
open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry AnalyticGeometry.Picard

namespace KT3.IdealSequence
noncomputable section
variable {Y : TopCat.{0}} {A : Atlas Y} {R : LocRingSpC}

abbrev defining (i : A.object ⟶ R) : DefiningIdeal R :=
  vanishing R (Set.range i.val.base)

theorem mem (i : A.object ⟶ R) (U : Opens R.space) (s : Sections R.space U) :
    s ∈ (defining i).onOpen U ↔ (restriction i).hom.app (op U) s = 0 := by
  rw [defining,vanishing_iff]
  let V := (Opens.map i.val.base).obj U
  change _ ↔ i.val.c.app (op U) s = 0
  constructor
  · intro h
    apply Subtype.ext
    funext y
    have e := LocRingSpC.remark_3_95 i (V := U) y s
    exact (Atlas.value (A := A) (W := V) (i.val.c.app (op U) s) y).symm.trans
      (e.trans (h _ ⟨y.val,rfl⟩))
  · intro h x hx
    obtain ⟨y,hy⟩ := hx
    rcases x with ⟨x,hx⟩
    change i.val.base y = x at hy
    subst x
    have e := LocRingSpC.remark_3_95 i (V := U) ⟨y,hx⟩ s
    rw [h,map_zero] at e
    exact e.symm

abbrev forgetIdeal (i : A.object ⟶ R) : AbSheaf R.space.toTopCat :=
  (SheafOfModules.toSheaf (structureSheaf R)).obj (defining i).asModule

abbrev inclusion (i : A.object ⟶ R) : forgetIdeal i ⟶ O R :=
  (SheafOfModules.toSheaf (structureSheaf R)).map (defining i).sub.ι

theorem composite (i : A.object ⟶ R) : inclusion i ≫ restriction i = 0 := by
  ext U s
  exact (mem i U.unop s.val).mp s.property

variable (i : A.object ⟶ R) {M : AbSheaf R.space.toTopCat}

def lift (f : M ⟶ O R) (h : f ≫ restriction i = 0) : M ⟶ forgetIdeal i where
  hom := {
    app := fun U => AddCommGrpCat.ofHom {
      toFun := fun s => ⟨f.hom.app U s, (mem i U.unop _).mpr
        (congrArg (fun g : M ⟶ direct i => g.hom.app U s) h)⟩
      map_zero' := Subtype.ext (map_zero (f.hom.app U).hom)
      map_add' := fun s t => Subtype.ext (map_add (f.hom.app U).hom s t) }
    naturality := by
      intro U V j
      ext s
      exact Subtype.ext (ConcreteCategory.congr_hom (f.hom.naturality j) s) }

def kernelFork : IsLimit (KernelFork.ofι (inclusion i) (composite i)) :=
  KernelFork.IsLimit.ofι _ _ (fun f h => lift i f h)
    (by intro M f h; ext U s; rfl)
    (by
      intro M f h g he
      ext U s
      exact Subtype.ext (congrArg (fun w : M ⟶ O R => w.hom.app U s) he))

def kernelIso : forgetIdeal i ≅ ideal i :=
  (kernelFork i).conePointUniqueUpToIso (limit.isLimit _)

theorem defining_zero [CompactSpace Y] [ConnectedSpace Y]
    (hi : ClosedEmbedding.Presentation i)
    (hin : Function.Injective (Sheaf.H.map (restriction i) 1)) :
    Subsingleton (Hs (forgetIdeal i) 1) := by
  have hs := ideal_zero hi hin
  have e (x : Hs (forgetIdeal i) 1) :
      Sheaf.H.map (kernelIso i).inv 1 (Sheaf.H.map (kernelIso i).hom 1 x) = x := by
    rw [← Sheaf.H.map_comp_apply,Iso.hom_inv_id]
    exact OrderedCech.Comparison.map_id x
  exact (Function.LeftInverse.injective e).subsingleton

end
end KT3.IdealSequence
#print axioms KT3.IdealSequence.mem
#print axioms KT3.IdealSequence.kernelIso
#print axioms KT3.IdealSequence.defining_zero
