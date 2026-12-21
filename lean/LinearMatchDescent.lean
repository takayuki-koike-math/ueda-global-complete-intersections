import LinearMatchLocal

/-! # Descent of the prescribed local equation -/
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

theorem match_below {a : Frame M V} {b : Frame (sheaf i) W} {e : Frame M W}
    {l : V ≤ W} (h : LocalEqn i s a (shrink b l)) (g : coeff a e le_rfl l = 1) :
    resR (X := AX.object.space.toRingedSpace) l (eqn b) =
      resR (X := AX.object.space.toRingedSpace) l (val e le_rfl (resM le_top (s 0))) := by
  have hx : resR (X := AX.object.space.toRingedSpace) l (eqn b) =
      val a le_rfl (resM le_top (s 0)) := (eqn_res b l).trans h
  rw [hx,← val_res,Descent.res_comp,Framing.val_change a e le_rfl l,g,one_mul]

theorem match_locality {b : Frame (sheaf i) W} {e : Frame M W}
    (h : ∀ x : W, ∃ (T : Opens X) (k : T ≤ W), x.val ∈ T ∧
      ∃ a : Frame M T, LocalEqn i s a (shrink b k) ∧ coeff a e le_rfl k = 1) :
    LocalEqn i s e b := by
  unfold LocalEqn
  apply Subtype.ext
  funext x
  obtain ⟨T,k,hx,a,ha,hc⟩ := h x
  let y : T := ⟨x.val,hx⟩
  exact congrArg (fun r : AX.Ring T => r.val y) (match_below ha hc)

end
end KT3.CI
#print axioms KT3.CI.match_below
#print axioms KT3.CI.match_locality
