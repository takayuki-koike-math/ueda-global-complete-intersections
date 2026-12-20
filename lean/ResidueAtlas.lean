import PoleInclusion
import ANNS.ChapterII.RingedClassification
import ANNS.ChapterII.RingedRankLinear

/-! # The residue morphism from local matching frames

The frame of the target line lives on the inverse image of each open set.
Equality of the two scalar changes of coordinates on the divisor suffices
for the local formula to descend as a morphism of modules.
-/

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual
open Descent Descent.Frame
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5800
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 180000

namespace KT3.ResidueStalks
noncomputable section

namespace ScalarRestriction
variable {X Y : RingedSpace.{0}} (f : Y ⟶ X)
  {M : Modules.Mod X} {N : Modules.Mod Y} {T U V W : Opens X}

abbrev pre (U : Opens X) : Opens Y := (Opens.map f.hom.base).obj U
theorem mono (h : T ≤ U) : pre f T ≤ pre f U := fun _ hx ↦ h hx

abbrev scalar (T : Opens X) : R X T →+* R Y (pre f T) := (f.hom.c.app (op T)).hom

theorem res_scalar (k : W ≤ T) (a : R X T) :
    resR (mono f k) (scalar f T a) = scalar f W (resR k a) :=
  (ConcreteCategory.congr_hom (f.hom.c.naturality (homOfLE k).op) a).symm

variable (e : Frame M U) (b : Frame N (pre f U))

def piece (h : T ≤ U) : sec M T →ₗ[R X T] sec ((Modules.direct f).obj N) T where
  toFun a := vec b (mono f h) (scalar f T (val e h a))
  map_add' a c := by rw [map_add,map_add,map_add]
  map_smul' r a := by
    change vec b _ (scalar f T (val e h (r • a))) =
      scalar f T r • vec b _ (scalar f T (val e h a))
    rw [map_smul,smul_eq_mul,map_mul,← smul_eq_mul,map_smul]

theorem piece_res (h : T ≤ U) (k : W ≤ T) (a : sec M T) :
    resM k (piece f e b h a) = piece f e b (k.trans h) (resM k a) := by
  change resM (mono f k) (vec b (mono f h) (scalar f T (val e h a))) =
    vec b _ (scalar f W (val e _ (resM k a)))
  rw [← vec_res,val_res,res_scalar]

theorem coeff_res {L : RingedSpace.{0}} {F : Modules.Mod L} {D E G H : Opens L}
    (s : Frame F D) (t : Frame F E) (h : G ≤ D) (k : G ≤ E) (l : H ≤ G) :
    resR l (coeff s t h k) = coeff s t (l.trans h) (l.trans k) := by
  rw [coeff,← val_res,← vec_res,map_one,coeff]

theorem piece_agree (e' : Frame M V) (b' : Frame N (pre f V))
    (matchCoeff : scalar f (U ⊓ V) (coeff e e' inf_le_left inf_le_right) =
       coeff b b' (mono f inf_le_left) (mono f inf_le_right))
    (h : T ≤ U) (k : T ≤ V) (a : sec M T) :
    piece f e b h a = piece f e' b' k a := by
  have ht : scalar f T (coeff e e' h k) = coeff b b' (mono f h) (mono f k) := by
    have he := congrArg (resR (mono f (le_inf h k))) matchCoeff
    rwa [res_scalar f (le_inf h k),coeff_res,coeff_res] at he
  apply (Framing.coord b (mono f h)).injective
  change val b _ (vec b _ (scalar f T (val e h a))) =
    val b _ (vec b' _ (scalar f T (val e' k a)))
  rw [val_vec,Framing.val_change b b' _ (mono f k),val_vec,
    Framing.val_change e e' h k a,map_mul,ht]

/-- Two local coordinate systems with identical changes after restriction. -/
structure Matching (f : Y ⟶ X) (M : Modules.Mod X) (N : Modules.Mod Y) where
  I : Type
  U : I → Opens X
  cover : iSup U = ⊤
  simple : ∀ j, Frame M (U j)
  along : ∀ j, Frame N (pre f (U j))
  transition : ∀ j k, scalar f (U j ⊓ U k) (coeff (simple j) (simple k) inf_le_left inf_le_right) =
    coeff (along j) (along k) (mono f inf_le_left) (mono f inf_le_right)

namespace Matching
variable {f} (D : Matching f M N)

def pieces : LocalMap M ((Modules.direct f).obj N) D.U where
  map j _ h := piece f (D.simple j) (D.along j) h
  natural j _ _ h k := piece_res f (D.simple j) (D.along j) h k
  agree j k _ h l := piece_agree f (D.simple j) (D.along j)
    (D.simple k) (D.along k) (D.transition j k) h l

def residue : M ⟶ (Modules.direct f).obj N := D.pieces.hom D.cover

theorem residue_res (j : D.I) (h : W ≤ D.U j) (k : W ≤ T) (a : sec M T) :
    resM k (D.residue.val.app (op T) a) =
      vec (D.along j) (mono f h) (scalar f W (val (D.simple j) h (resM k a))) :=
  D.pieces.formula D.cover a j k h

theorem residue_local (j : D.I) (h : T ≤ D.U j) (a : sec M T) :
    D.residue.val.app (op T) a =
      vec (D.along j) (mono f h) (scalar f T (val (D.simple j) h a)) := by
  have he := D.residue_res j h le_rfl a
  rw [Framing.resM_id,Framing.resM_id] at he
  exact he

theorem residue_unique (p : M ⟶ (Modules.direct f).obj N)
    (hp : ∀ j {T : Opens X} (h : T ≤ D.U j) (a : sec M T),
      val (D.along j) (mono f h) (p.val.app (op T) a) = scalar f T (val (D.simple j) h a)) :
    p = D.residue := by
  ext T a
  apply sec_ext D.cover
  intro j
  rw [D.residue_res j inf_le_right]
  have he := PresheafOfModules.naturality_apply p.val
    (homOfLE (inf_le_left : T.unop ⊓ D.U j ≤ T.unop)).op a
  exact he.symm.trans ((vec_val (D.along j) (mono f inf_le_right) _).symm.trans
    (congrArg (vec (D.along j) (mono f inf_le_right)) (hp j inf_le_right _)))

/-- The adjoint of the assembled residue, without any assumption on the
inclusion of regular forms. -/
def adjoint : (Modules.inverse f).obj M ⟶ N :=
  (Modules.homEquiv f M N).symm D.residue

theorem via_unit : (Modules.proposition_3_99_ii f).unit.app M ≫
    (Modules.direct f).map D.adjoint = D.residue := by
  exact (Modules.homEquiv f M N).apply_symm_apply D.residue

end Matching
end ScalarRestriction

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {d : ℕ}

/-- Local data for the residue. The pole frames are on X and the top
forms on Y only need frames over the respective inverse images. -/
abbrev ResidueAtlas (i : A.object ⟶ AX.object) (bx : AX.Pure (d+1)) (by' : A.Pure d) :=
  ScalarRestriction.Matching i.val.toShHom (pole i bx) (canonical by')

end
end KT3.ResidueStalks
#print axioms KT3.ResidueStalks.ScalarRestriction.Matching.residue
#print axioms KT3.ResidueStalks.ScalarRestriction.Matching.residue_unique
#print axioms KT3.ResidueStalks.ScalarRestriction.Matching.via_unit