import SliceIdealLine

/-! # Matching a transverse section with a prescribed ideal generator locally -/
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

theorem match_on (a : Frame M V) (f : Frame (sheaf i) V) (ha : LocalEqn i s a f)
    (b : Frame (sheaf i) W) (l : T ≤ V) (k : T ≤ W) :
    ∃ e : Frame M T, LocalEqn i s e (shrink b k) := by
  obtain ⟨e,he⟩ := FlatIdeal.prescribed a l (Descent.Frame.trans b f k l)
  change coeff a e l le_rfl = coeff b f k l at he
  refine ⟨e,?_⟩
  have h := eqn_multiple b k (vec f l 1)
  rw [eqn_res,ha.sub l,Framing.val_change a e l le_rfl,he] at h
  have hu : IsUnit (coeff b f k l) := (Descent.Frame.trans b f k l).isUnit
  apply hu.mul_right_inj.mp
  exact h.symm

theorem match_at (hM : Modules.Invertible M) (h : IsTransverse i bx s)
    (hz : NoOtherZeros i s) (b : Frame (sheaf i) W) (x : W) :
    ∃ (T : Opens X) (k : T ≤ W), x.val ∈ T ∧ ∃ e : Frame M T, LocalEqn i s e (shrink b k) := by
  obtain ⟨U,hu,⟨a⟩⟩ := slice_frame hM x.val
  obtain ⟨V,hv,a',f,he⟩ := equation_near h hz (show x.val ∈ U ⊓ W from ⟨hu,x.property⟩)
    (shrink a inf_le_left) (shrink b inf_le_right)
  exact ⟨V ⊓ W,inf_le_right,⟨hv,x.property⟩,match_on a' f he b inf_le_left inf_le_right⟩

theorem match_unique {a : Frame M V} {c : Frame M T} {b : Frame (sheaf i) W}
    {l : V ≤ W} {k : T ≤ W} (h : LocalEqn i s a (shrink b l))
    (g : LocalEqn i s c (shrink b k)) :
    coeff a c (show V ⊓ T ≤ V from inf_le_left) inf_le_right = 1 := by
  rw [h.opposite g]
  change val b (inf_le_left.trans l : V ⊓ T ≤ W) (vec b (inf_le_left.trans l) 1) = 1
  rw [val_vec]

end
end KT3.CI
#print axioms KT3.CI.match_on
#print axioms KT3.CI.match_at
#print axioms KT3.CI.match_unique
