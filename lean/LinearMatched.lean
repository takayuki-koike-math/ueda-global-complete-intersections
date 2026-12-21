import LinearMatchDescent
import LinearFrameGlue

/-! # A line frame matching the chosen ideal generator on its entire domain -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

open ANNS.ChapterIII.ComplexTangent
open KT3.VectorJet
open KT3.SerreRestriction.StepTwo.ProductCover (IdealOrder)
namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J : Type} {U : J → Opens Y}
    {j k : J} {p : Y} {m : ℕ}


open Descent Descent.Frame
variable {M : Modules.Mod AX.object.space.toRingedSpace}
    {V W T : Opens X} {x : X}

open KT3.IdealSequence
open KT3.ResidueStalks.VolumeFrame (shrink)
variable {s : Fin 1 → Frame.sec M ⊤} {bx : AX.Pure (n+1)}

theorem matched_frame (hM : Modules.Invertible M) (h : IsTransverse i bx s)
    (hz : NoOtherZeros i s) (b : Frame (sheaf i) W) :
    ∃ e : Frame M W, LocalEqn i s e b := by
  choose R k hr a ha using match_at hM h hz b
  obtain ⟨e,he⟩ := glue_frames (AX := AX) k (fun x hx => ⟨⟨x,hx⟩,hr ⟨x,hx⟩⟩) a
    (fun j l => match_unique (ha j) (ha l))
  exact ⟨e,match_locality (fun x => ⟨R x,k x,hr x,a x,ha x,he x⟩)⟩

end
end KT3.CI
#print axioms KT3.CI.matched_frame
