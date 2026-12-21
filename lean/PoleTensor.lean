module

public import PoleFrame

/-! # Tensor powers of the dual ideal and their local coordinates

For a local generator of the ideal of a divisor, the dual frame gives
one pole. Iterate the actual sheaf tensor product and keep track of its
coordinates on arbitrary subopens of a double intersection.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 160000

namespace KT3.PoleTensor
noncomputable section
universe u
variable {X : RingedSpace.{u}} {M I : Modules.Mod X} {U V T : Opens X}

/-- The sheaf M tensored with ν copies of the dual of I. -/
def twist (M I : Modules.Mod X) : ℕ → Modules.Mod X
  | 0 => M
  | ν + 1 => PoleFrame.bundle (twist M I ν) I

variable (hI : Modules.FiniteLocallyFree I) (e : Frame M U) (b : Frame I U)

/-- A section in this frame is represented by its holomorphic numerator. -/
def frame (hI : Modules.FiniteLocallyFree I) (e : Frame M U) (b : Frame I U) :
    (ν : ℕ) → Frame (twist M I ν) U
  | 0 => e
  | ν + 1 => PoleFrame.simple hI (frame hI e b ν) b

theorem coeff_frame (ν : ℕ) (e' : Frame M V) (b' : Frame I V) (h : T ≤ U) (k : T ≤ V) :
    coeff (frame hI e b ν) (frame hI e' b' ν) h k =
      coeff e e' h k * coeff b' b k h ^ ν := by
  induction ν with
  | zero => rw [pow_zero,mul_one]; rfl
  | succ ν ih =>
    change coeff (PoleFrame.simple hI (frame hI e b ν) b)
      (PoleFrame.simple hI (frame hI e' b' ν) b') h k = _
    rw [PoleFrame.coeff_simple,ih,pow_succ,mul_assoc]

theorem val_change (ν : ℕ) (e' : Frame M V) (b' : Frame I V) (h : T ≤ U) (k : T ≤ V)
    (z : sec (twist M I ν) T) :
    val (frame hI e b ν) h z = (coeff e e' h k * coeff b' b k h ^ ν) *
      val (frame hI e' b' ν) k z := by
  rw [Framing.val_change _ (frame hI e' b' ν) h k,coeff_frame]

end
end KT3.PoleTensor
#print axioms KT3.PoleTensor.frame
#print axioms KT3.PoleTensor.coeff_frame
#print axioms KT3.PoleTensor.val_change
