import DPGlobalSections
import DPTransformLine
import DPUpTopology
import DPLiftCurveRange

/-! # One point on the original flag and the corresponding blow-up models -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical ContDiff ComplexOrder
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation.Hodge
open ComplexGeometry.AnalyticGeometry.Exhaustion
open ANNS.ChapterIII.Ohsawa
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 65536

open AnalyticGeometry KodairaEmbedding
attribute [local instance] OrderedCech.has_ext

namespace KT3.CI.DP
noncomputable section


open CurveIndex Cartier Cartier.Twist Principal

open PointBlowup

namespace Down

variable {r : ℕ} (V : Fin (r+2) → Stage)
    (cuts : ∀ j : Fin (r+1), Cut (V j.castSucc) (V j.succ) (j.val+1))

/-- Inclusion into the original stage of dimension k+1. -/
def incl : ∀ k, ∀ hk : k < r+2, (V 0).A.object ⟶ (V ⟨k,hk⟩).A.object
  | 0, _ => 𝟙 _
  | k+1, hk => incl k (by omega) ≫ (cuts ⟨k,Nat.lt_of_succ_lt_succ hk⟩).i

theorem incl_closed (k : ℕ) (hk : k < r+2) :
    ClosedEmbedding.Presentation (incl V cuts k hk) := by
  induction k with
  | zero =>
    rw [incl]
    let G : Flag 0 := Flag.ofCuts (fun _ => V 0) (fun _ h => False.elim (Nat.not_lt_zero _ h))
    exact G.inclusion_closed 0 le_rfl
  | succ k ih =>
    rw [incl]
    exact composite_closed (ih _) (cuts _).closed

abbrev curve := incl V cuts (r+1) (Nat.lt_succ_self _)

variable (q : (V 0).X)

/-- All centers are images of one and the same point. -/
abbrev marked (k : ℕ) (hk : k < r+1) : (V (Fin.succ ⟨k,hk⟩)).X :=
  (incl V cuts (k+1) (Nat.succ_lt_succ hk)).val.base q

abbrev Charts := ∀ k, ∀ hk : k < r+1,
  Center (V (Fin.succ ⟨k,hk⟩)).A (marked V cuts q k hk) (k+1)

def charts (b : ∀ j, (V j).A.Pure (j.val+1)) : Charts V cuts q :=
  fun k hk => Center.choose (b (Fin.succ ⟨k,hk⟩) _)

theorem marked_next (k : ℕ) (h : k+1 < r+1) :
    (cuts ⟨k+1,h⟩).i.val.base (marked V cuts q k (Nat.lt_of_succ_lt h)) =
      marked V cuts q (k+1) h := by
  rfl

end Down

/-- Bookkeeping for the natural-number indexing of the flag. Each
stage is the actual point blow-up with its corrected line. -/
inductive Realizes (T : Stage) [T2Space T.X] {k : ℕ} {p : T.X}
    (c : Center T.A p (k+1)) : (Z : Stage) → (Z.A.object ⟶ T.A.object) → Prop
  | actual : Realizes T c (pointStage T c) c.morphism

namespace Realizes
variable {T : Stage} [T2Space T.X] {k : ℕ} {p : T.X}
    {c : Center T.A p (k+1)} {Z : Stage} {π : Z.A.object ⟶ T.A.object} (w : Realizes T c Z π)
include w

theorem eq_stage : Z = pointStage T c := by cases w; rfl

theorem connected [ConnectedSpace T.X] : ConnectedSpace Z.X := by
  cases w
  exact Strict.up_connected c

theorem model [CompactSpace T.X] (b : T.A.Pure (k+2))
    (hg : ∃ g : Fundamental.Metric (c.pure b), g.Kahler) :
    PointModel T k Z := by
  cases w
  obtain ⟨g,h⟩ := hg
  exact PointModel.of_center T c b g h

end Realizes

end
end KT3.CI.DP
#print axioms KT3.CI.DP.Down.incl_closed
#print axioms KT3.CI.DP.Down.marked_next
#print axioms KT3.CI.DP.Realizes.eq_stage
#print axioms KT3.CI.DP.Realizes.connected
#print axioms KT3.CI.DP.Realizes.model
