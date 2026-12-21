import ANNS.ChapterII.FramePullbackTransition

/-! # Pullback of arbitrary frames of a line sheaf

A pair of frames may be specified only on a neighborhood of the image.
No choice of an atlas covering the ambient space is needed. -/
open CategoryTheory TopologicalSpace AlgebraicGeometry
open ANNS.ChapterII.Ringed
open Modules Descent Descent.Frame RankDescent PullbackStalk
namespace KT3.LinePull
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    {M : Modules.Mod Y} {U V T : Opens Y} {A B : Opens X}

/-- Recover the one-coordinate trivialization of the frame. -/
def one (e : Frame M U) : Triv M U 1 where
  coord h := (Framing.coord e h).trans (RankDescent.singleton _).symm
  res h k a _ := val_res e h k a

def along (e : Frame M U) (h : A ≤ PullbackStalk.preimage f U) :
    Frame ((inverse f).obj M) A :=
  ((FramePullback.triv f (one e)).restrict h).lineFrame

theorem transition (e : Frame M U) (g : Frame M V)
    (he : A ≤ PullbackStalk.preimage f U) (hg : B ≤ PullbackStalk.preimage f V)
    (hu : T ≤ U) (hv : T ≤ V) (ha : PullbackStalk.preimage f T ≤ A)
    (hb : PullbackStalk.preimage f T ≤ B) :
    coeff (along f e he) (along f g hg) ha hb =
      FramePullback.ringMap f T (coeff e g hu hv) := by
  change coeff (FramePullback.triv f (one e)).lineFrame
    (FramePullback.triv f (one g)).lineFrame
    (FramePullback.le f hu) (FramePullback.le f hv) = _
  rw [Triv.line_change,FramePullback.change f (one e) (one g) hu hv]
  change FramePullback.ringMap f T (((one e).change (one g) hu hv).val 0 0) = _
  rw [← Triv.line_change]
  rfl

end
end KT3.LinePull
#print axioms KT3.LinePull.along
#print axioms KT3.LinePull.transition
