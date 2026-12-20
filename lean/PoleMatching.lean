import PoleFrame
import ResidueAtlas

/-! # Descending a residue from the two ambient transition laws -/
open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame KT3.PoleFrame
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 150000

namespace KT3.ResidueStalks.ScalarRestriction.Matching
noncomputable section
variable {X Y : RingedSpace.{0}} (f : Y ⟶ X)
  {W I : Modules.Mod X} {N : Modules.Mod Y} (hI : Modules.FiniteLocallyFree I)
  {J : Type} (U : J → Opens X) (cover : iSup U = ⊤)
  (w : ∀ j, Frame W (U j)) (a : ∀ j, Frame I (U j))
  (b : ∀ j, Frame N (pre f (U j)))

/-- The restricted change of top-form coordinates splits into the normal
and tangential changes. Only the full double intersections are needed. -/
def Change : Prop :=
  ∀ j k, scalar f (U j ⊓ U k) (coeff (w j) (w k) inf_le_left inf_le_right) =
    scalar f (U j ⊓ U k) (coeff (a j) (a k) inf_le_left inf_le_right) *
      coeff (b j) (b k) (mono f inf_le_left) (mono f inf_le_right)

variable (hc : Change f U w a b)

include hc in
theorem transition_simple (j k : J) :
    scalar f (U j ⊓ U k) (coeff (PoleFrame.simple hI (w j) (a j)) (PoleFrame.simple hI (w k) (a k))
      inf_le_left inf_le_right) =
      coeff (b j) (b k) (mono f inf_le_left) (mono f inf_le_right) := by
  rw [coeff_simple,map_mul,hc j k,mul_right_comm,← map_mul,coeff_inv,map_one,one_mul]

def ofFrames : Matching f (bundle W I) N where
  I := J
  U := U
  cover := cover
  simple j := PoleFrame.simple hI (w j) (a j)
  along := b
  transition j k := transition_simple f hI U w a b hc j k

theorem ofFrames_residue (j : J) {T : Opens X} (h : T ≤ U j) (z : sec (bundle W I) T) :
    val (b j) (mono f h) ((ofFrames f hI U cover w a b hc).residue.val.app (op T) z) =
      scalar f T (val (w j) h
        (InternalHom.atOpen ((comparison hI W).hom.val.app (op T) z) le_rfl (vec (a j) h 1))) := by
  rw [(ofFrames f hI U cover w a b hc).residue_local j h]
  exact (val_vec (b j) (mono f h) _).trans (congrArg (scalar f T) (val_simple hI (w j) (a j) h z))

theorem ofFrames_unique (p : bundle W I ⟶ (Modules.direct f).obj N)
    (hp : ∀ j {T : Opens X} (h : T ≤ U j) (z : sec (bundle W I) T),
      val (b j) (mono f h) (p.val.app (op T) z) =
        scalar f T (val (w j) h
          (InternalHom.atOpen ((comparison hI W).hom.val.app (op T) z) le_rfl (vec (a j) h 1)))) :
    p = (ofFrames f hI U cover w a b hc).residue := by
  apply (ofFrames f hI U cover w a b hc).residue_unique
  intro j T h z
  exact (hp j h z).trans (congrArg (scalar f T) (val_simple hI (w j) (a j) h z).symm)

end
end KT3.ResidueStalks.ScalarRestriction.Matching

open ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual
namespace KT3.ResidueStalks
open ScalarRestriction

/-- The three independent frames are for Ωⁿ, the ideal of Y and the
canonical sheaf of Y. The pole frame is computed from the first two. -/
noncomputable def ResidueAtlas.ofFrames
    {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {d : ℕ}
    {i : A.object ⟶ AX.object}
    (bx : AX.Pure (d+1)) (by' : A.Pure d)
    {J : Type} (U : J → Opens X) (cover : iSup U = ⊤)
    (w : ∀ j, Frame (Tangent.omega bx (d+1)) (U j)) (a : ∀ j, Frame (sheaf i) (U j))
    (b : ∀ j, Frame (canonical by') (pre i.val.toShHom (U j)))
    (hc : Matching.Change i.val.toShHom U w a b) : ResidueAtlas i bx by' :=
  Matching.ofFrames i.val.toShHom
    (RankDescent.Frames.rank (M := sheaf i) (r := 1)
      ⟨J, U, cover, fun j => PoleFrame.one (a j)⟩).finite U cover w a b hc

end KT3.ResidueStalks
#print axioms KT3.ResidueStalks.ResidueAtlas.ofFrames
#print axioms KT3.ResidueStalks.ScalarRestriction.Matching.ofFrames_unique
#print axioms KT3.ResidueStalks.ScalarRestriction.Matching.ofFrames
#print axioms KT3.ResidueStalks.ScalarRestriction.Matching.ofFrames_residue