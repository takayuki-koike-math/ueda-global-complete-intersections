import PoleTensor
import ANNS.ChapterII.RankDescentTensorSection
import IdealFrameGradient

/-! # Frames for a line tensored with the ideal line -/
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

variable {X : AlgebraicGeometry.RingedSpace.{0}} {F I : Modules.Mod X}
    {U V T : Opens X}

abbrev K (F I : Modules.Mod X) := (Modules.tensor I).obj F

def dualFrame (b : Frame I U) : Frame (InternalHom.dual I) U :=
  (PoleFrame.one b).dual.lineFrame

theorem dualFrame_val (b : Frame I U) (h : T ≤ U) (s : sec (InternalHom.dual I) T) :
    val (dualFrame b) h s = InternalHom.eval s le_rfl (vec b h 1) := by
  have he := (PoleFrame.one b).dual_coord h s 0
  rw [PoleFrame.one_basis] at he
  exact he

theorem dualFrame_coeff (a : Frame I U) (b : Frame I V) (h : T ≤ U) (k : T ≤ V) :
    coeff (dualFrame a) (dualFrame b) h k = coeff b a k h := by
  let z := vec (dualFrame b) k 1
  have hz : val (dualFrame b) k z = 1 := val_vec _ _ _
  rw [dualFrame_val] at hz
  change val (dualFrame a) h z = _
  rw [dualFrame_val,PoleFrame.vec_change a b h k,map_smul,smul_eq_mul,hz,mul_one]

def kFrame (hI : Modules.FiniteLocallyFree I) (e : Frame F U) (b : Frame I U) :
    Frame (K F I) U :=
  ((((PoleFrame.one (dualFrame b)).hom (PoleFrame.one e)).restrict
    (le_inf le_rfl le_rfl)).transport (tensorHom F hI)).lineFrame

theorem kFrame_val (hI : Modules.FiniteLocallyFree I) (e : Frame F U) (b : Frame I U)
    (h : T ≤ U) (s : sec (K F I) T) :
    val (kFrame hI e b) h s = val e h
      (InternalHom.atOpen ((tensorHom F hI).hom.val.app (op T) s) le_rfl
        (vec (dualFrame b) h 1)) := by
  have he := (PoleFrame.one (dualFrame b)).hom_coord (PoleFrame.one e) h h
    ((tensorHom F hI).hom.val.app (op T) s) 0 0
  rw [PoleFrame.one_basis] at he
  exact he

theorem kCoeff (hI : Modules.FiniteLocallyFree I) (e : Frame F U) (b : Frame I U)
    (e' : Frame F V) (b' : Frame I V) (h : T ≤ U) (k : T ≤ V) :
    coeff (kFrame hI e b) (kFrame hI e' b') h k = coeff e e' h k * coeff b b' h k := by
  let z := vec (kFrame hI e' b') k 1
  have hz : val (kFrame hI e' b') k z = 1 := val_vec _ _ _
  rw [kFrame_val] at hz
  change val (kFrame hI e b) h z = _
  rw [kFrame_val,Framing.val_change e e' h k,
    PoleFrame.vec_change (dualFrame b) (dualFrame b') h k,dualFrame_coeff,
    map_smul,map_smul,smul_eq_mul,hz,mul_one]

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.dualFrame_val
#print axioms KT3.CI.CLPT.dualFrame_coeff
#print axioms KT3.CI.CLPT.kFrame_val
#print axioms KT3.CI.CLPT.kCoeff
