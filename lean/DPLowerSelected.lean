import DPLowerMemberCut

/-! # §2.1. Constructing the flag in the original ambient manifold -/
open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle AnalyticGeometry.Cartier.Pullback
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down
noncomputable section

open AnalyticGeometry
open CurveIndex
attribute [local instance] CurveIndex.carrierCompact
variable {T : Stage} [T2Space T.X] [CompactSpace T.X]
    [SecondCountableTopology T.X] [ConnectedSpace T.X] {r : ℕ}
    {s : Fin (r+1) → sec T.L.sheaf ⊤} (P : Selected s) (b : T.A.Pure (r+2))


abbrev Selected.level (j : Fin (r+2)) := (P.row b j).V

def Selected.Transverse : Prop :=
  ∀ j : Fin (r+1), (P.row b j.succ).Transverse s j

variable (tr : P.Transverse b)

def Selected.cuts (j : Fin (r+1)) :
    Cut (P.level b j.castSucc) (P.level b j.succ) (j.val+1) :=
  (Member.cut_exists j (P.row b j.castSucc) (P.row b j.succ) (tr j)).choose

theorem Selected.commutes (j : Fin (r+1)) :
    (P.cuts b tr j).i ≫ (P.row b j.succ).incl = (P.row b j.castSucc).incl :=
  (Member.cut_exists j (P.row b j.castSucc) (P.row b j.succ) (tr j)).choose_spec

theorem Selected.incl_comp (k : ℕ) (hk : k < r+2) :
    incl (P.level b) (P.cuts b tr) k hk ≫ (P.row b ⟨k,hk⟩).incl = (P.row b 0).incl := by
  induction k with
  | zero => rw [incl,Category.id_comp]; rfl
  | succ k ih =>
    let j : Fin (r+1) := ⟨k,Nat.lt_of_succ_lt_succ hk⟩
    rw [incl,Category.assoc]
    exact (congrArg (fun f => incl (P.level b) (P.cuts b tr) k (by omega) ≫ f)
      (P.commutes b tr j)).trans (ih _)

theorem Selected.curve_eq :
    curve (P.level b) (P.cuts b tr) ≫ (P.row b (Fin.last (r+1))).incl = (P.row b 0).incl :=
  P.incl_comp b tr _ _

theorem Selected.point (q : T.X) (hq : ∀ j, q ∈ Strict.zeroSet s j) :
    ∃ p : (P.level b 0).X, (P.row b (Fin.last (r+1))).incl.val.base
        ((curve (P.level b) (P.cuts b tr)).val.base p) = q := by
  have hq' : q ∈ Set.range (show (P.level b 0).X → T.X from (P.row b 0).incl.val.base) := by
    rw [(P.row b 0).image_eq]
    exact fun j _ => hq j
  obtain ⟨p,hp⟩ := hq'
  exact ⟨p,(congrArg (fun f : (P.level b 0).A.object ⟶ T.A.object => f.val.base p)
    (P.curve_eq b tr)).trans hp⟩

/-- Degree of the polarization restricted to the common zero curve. -/
def Selected.degree : ℤ := by
  let := (P.row b 0).t2
  let := (P.row b 0).countable
  let := (P.row b 0).compact
  let := (P.row b 0).connected
  exact algebraicDegree (P.row b 0).b (Line.cl (P.level b 0).L)

end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Selected.commutes
#print axioms KT3.CI.DP.Down.Selected.incl_comp
#print axioms KT3.CI.DP.Down.Selected.curve_eq
#print axioms KT3.CI.DP.Down.Selected.point
