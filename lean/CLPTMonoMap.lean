import CLPTMonoFrame

/-! # The canonical inclusion from an ideal twist into a pole twist -/
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame RankDescent
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry KT3.IdealSequence
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.CLPT
noncomputable section

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object}
    {F : Modules.Mod AX.object.space.toRingedSpace} {U T : Opens X}

def idealSection (i : A.object ⟶ AX.object) (T : Opens X) :
    sec (InternalHom.dual (sheaf i)) T :=
  InternalHom.ofHom (M := sheaf i)
    (N := InternalHom.scalars AX.object.space.toRingedSpace) (defining i).sub.ι T

theorem idealSection_val (b : Frame (sheaf i) U) (h : T ≤ U) :
    val (dualFrame b) h (idealSection i T) = resR h (eqn b) := by
  rw [dualFrame_val]
  exact (eqn_res b h).symm

theorem idealSection_vec (b : Frame (sheaf i) U) (h : T ≤ U) :
    idealSection i T = resR (X := AX.object.space.toRingedSpace) h (eqn b) • vec (dualFrame b) h 1 := by
  rw [← idealSection_val b h,← map_smul,smul_eq_mul,mul_one,vec_val]

def applyIdeal (i : A.object ⟶ AX.object) (F : Modules.Mod AX.object.space.toRingedSpace)
    (T : Opens X) :
    sec (InternalHom.homSheaf (InternalHom.dual (sheaf i)) F) T →ₗ[R AX.object.space.toRingedSpace T]
      sec F T where
  toFun g := InternalHom.atOpen g le_rfl (idealSection i T)
  map_add' _ _ := rfl
  map_smul' r g := by
    change resR (le_refl T) r • InternalHom.atOpen g le_rfl (idealSection i T) =
      r • InternalHom.atOpen g le_rfl (idealSection i T)
    rw [Descent.Atlas.idR]

def cancelIdeal (i : A.object ⟶ AX.object) (F : Modules.Mod AX.object.space.toRingedSpace) :
    InternalHom.homSheaf (InternalHom.dual (sheaf i)) F ⟶ F := by
  refine InternalHom.toHom ⟨fun j => applyIdeal i F j.val,?_⟩
  intro U T k h g
  exact InternalHom.natural g le_rfl h (idealSection i U)

/-- Apply the tensor-Hom identification to evaluate on the ideal inclusion. -/
def base (hI : Modules.FiniteLocallyFree (sheaf i))
    (F : Modules.Mod AX.object.space.toRingedSpace) : K F (sheaf i) ⟶ F :=
  (tensorHom F hI).hom ≫ cancelIdeal i F

theorem base_val (hI : Modules.FiniteLocallyFree (sheaf i)) (e : Frame F U)
    (b : Frame (sheaf i) U) (h : T ≤ U) (s : sec (K F (sheaf i)) T) :
    val e h ((base hI F).val.app (op T) s) = resR h (eqn b) * val (kFrame hI e b) h s := by
  change val e h (InternalHom.atOpen ((tensorHom F hI).hom.val.app (op T) s)
    le_rfl (idealSection i T)) = _
  rw [idealSection_vec b h,map_smul,map_smul,smul_eq_mul,kFrame_val]

def addPole (i : A.object ⟶ AX.object) (F : Modules.Mod AX.object.space.toRingedSpace) :
    F ⟶ InternalHom.homSheaf (sheaf i) F := by
  refine InternalHom.toHom ⟨fun j =>
    (InternalHom.tensorPair (sheaf i) F j.val).flip (idealSection i j.val),?_⟩
  intro U T k h s
  exact InternalHom.rankOne_res s (idealSection i U) h

def rise (hI : Modules.FiniteLocallyFree (sheaf i))
    (F : Modules.Mod AX.object.space.toRingedSpace) : F ⟶ PoleFrame.bundle F (sheaf i) :=
  addPole i F ≫ (PoleFrame.comparison hI F).inv

theorem rise_val (hI : Modules.FiniteLocallyFree (sheaf i)) (e : Frame F U)
    (b : Frame (sheaf i) U) (h : T ≤ U) (s : sec F T) :
    val (PoleFrame.simple hI e b) h ((rise hI F).val.app (op T) s) =
      resR h (eqn b) * val e h s := by
  rw [PoleFrame.val_simple]
  have he : (PoleFrame.comparison hI F).hom.val.app (op T) ((rise hI F).val.app (op T) s) =
      InternalHom.rankOne s (idealSection i T) := by
    change ((rise hI F ≫ (PoleFrame.comparison hI F).hom).val.app (op T) s) = _
    rw [rise,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    rfl
  rw [he,InternalHom.rankOne_apply,Framing.resM_id,map_smul,smul_eq_mul]
  exact congrArg (· * val e h s) (eqn_res b h).symm

def inclusion (hI : Modules.FiniteLocallyFree (sheaf i))
    (F : Modules.Mod AX.object.space.toRingedSpace) :
    (d : ℕ) → K F (sheaf i) ⟶ PoleTensor.twist F (sheaf i) d
  | 0 => base hI F
  | d+1 => inclusion hI F d ≫ rise hI (PoleTensor.twist F (sheaf i) d)

theorem inclusion_val (hI : Modules.FiniteLocallyFree (sheaf i)) (e : Frame F U)
    (b : Frame (sheaf i) U) (d : ℕ) (h : T ≤ U) (s : sec (K F (sheaf i)) T) :
    val (PoleTensor.frame hI e b d) h ((inclusion hI F d).val.app (op T) s) =
      resR h (eqn b) ^ (d+1) * val (kFrame hI e b) h s := by
  induction d with
  | zero => rw [pow_one]; exact base_val hI e b h s
  | succ d ih =>
    change val (PoleFrame.simple hI (PoleTensor.frame hI e b d) b) h
      ((rise hI (PoleTensor.twist F (sheaf i) d)).val.app (op T)
        ((inclusion hI F d).val.app (op T) s)) = _
    rw [rise_val,ih,← mul_assoc,← pow_succ']

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.idealSection_val
#print axioms KT3.CI.CLPT.idealSection_vec
#print axioms KT3.CI.CLPT.base_val
#print axioms KT3.CI.CLPT.rise_val
#print axioms KT3.CI.CLPT.inclusion_val
