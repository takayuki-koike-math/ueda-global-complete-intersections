module

public import ANNS.ChapterII.RankDescentLine
public import ANNS.ChapterII.RankDescentHomChart
public import ANNS.ChapterII.RankDescentTransport
public import ANNS.ChapterII.RingedClassification

/-! # Frames for a line tensored with the dual of another line

Use the sheafified tensor-Hom comparison. In the two chosen local
frames, a section of the tensor product is read by evaluating it on
the generator of the second line, then reading the first coordinate.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame RankDescent
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 160000

namespace KT3.PoleFrame
noncomputable section
universe u
variable {X : RingedSpace.{u}} {W I : Modules.Mod X} {U V T : Opens X}

def one (e : Frame W U) : Triv W U 1 where
  coord {D} h := (Framing.coord e h).trans (RankDescent.singleton (X := X) D).symm
  res h k a _ := val_res e h k a

theorem one_basis (e : Frame W U) (h : T ≤ U) : (one e).basis h 0 = vec e h 1 := by
  apply ((one e).coord h).injective
  rw [Triv.basis,LinearEquiv.apply_symm_apply]
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change (Pi.single 0 1 : Fin 1 → R X T) 0 = val e h (vec e h 1)
  rw [val_vec,Pi.single_eq_same]

abbrev bundle (W I : Modules.Mod X) := (Modules.tensor (InternalHom.dual I)).obj W

variable (hI : Modules.FiniteLocallyFree I) (w : Frame W U) (a : Frame I U)

def comparison (hI : Modules.FiniteLocallyFree I) (W : Modules.Mod X) :
    bundle W I ≅ InternalHom.homSheaf I W :=
  (InternalHom.proposition_3_108_tensor hI).app W

/-- The rank-one coordinate induced by w and the dual generator of a. -/
def simple : Frame (bundle W I) U :=
  ((((one a).hom (one w)).restrict (le_inf le_rfl le_rfl)).transport
    (comparison hI W)).lineFrame

theorem val_simple (h : T ≤ U) (z : sec (bundle W I) T) :
    val (simple hI w a) h z = val w h
      (InternalHom.atOpen ((comparison hI W).hom.val.app (op T) z) le_rfl (vec a h 1)) := by
  have he := (one a).hom_coord (one w) h h ((comparison hI W).hom.val.app (op T) z) 0 0
  rw [one_basis] at he
  exact he

theorem vec_change (b : Frame I V) (h : T ≤ U) (k : T ≤ V) :
    vec a h 1 = coeff b a k h • vec b k 1 := by
  rw [← map_smul,smul_eq_mul,mul_one,coeff,vec_val]

/-- The transition coefficient is the product of the forward coefficient
of W with the reverse coefficient of I. -/
theorem coeff_simple (w' : Frame W V) (a' : Frame I V) (h : T ≤ U) (k : T ≤ V) :
    coeff (simple hI w a) (simple hI w' a') h k =
      coeff w w' h k * coeff a' a k h := by
  let z := vec (simple hI w' a') k 1
  have hz : val (simple hI w' a') k z = 1 := val_vec _ _ _
  rw [val_simple] at hz
  change val (simple hI w a) h z = _
  rw [val_simple,Framing.val_change w w' h k,vec_change a a' h k,map_smul,map_smul,
    smul_eq_mul,hz,mul_one]

end
end KT3.PoleFrame
#print axioms KT3.PoleFrame.simple
#print axioms KT3.PoleFrame.val_simple
#print axioms KT3.PoleFrame.coeff_simple