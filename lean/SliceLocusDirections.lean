import SliceLocusSard
import SliceAtlasSard
import SliceZero

/-! # Existence of an open dense family of regular directions -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open Descent Descent.Frame AnalyticGeometry
open scoped Classical Topology
noncomputable section
namespace KT3.CI
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {n r N : ℕ} {p : Y} {x : X} {U V W : Opens X}
    {M : Modules.Mod AX.object.space.toRingedSpace}

variable [SecondCountableTopology X] {i : A.object ⟶ AX.object}
    {s : Fin (r+1) → Frame.sec M ⊤} {bx : AX.Pure (n+(r+1))}

theorem dense_regular (h : IsTransverse i bx s) (hz : NoOtherZeros i s) :
    Dense {v | Regular bx s v} :=
  dense_regular_of_thin (Sard.thin _ _) h hz

theorem exists_regular (h : IsTransverse i bx s) (hz : NoOtherZeros i s) :
    ∃ v, Regular bx s v := (dense_regular h hz).nonempty

/-- The family Ω of the compact-slices lemma may be taken to be the full
set of regular directions. -/
theorem regular_directions [CompactSpace X] (hM : Modules.Invertible M)
    (h : IsTransverse i bx s) (hz : NoOtherZeros i s) :
    ∃ Ω : Set (H r), IsOpen Ω ∧ Ω.Nonempty ∧ Dense Ω ∧ ∀ v ∈ Ω, Regular bx s v :=
  ⟨_,open_regular bx s hM,exists_regular h hz,dense_regular h hz,fun _ hv => hv⟩

end KT3.CI
end
#print axioms KT3.CI.dense_regular
#print axioms KT3.CI.exists_regular
#print axioms KT3.CI.regular_directions
