import DPDownModels
import DelPezzoTransforms
import DPRealizedCut

/-! # Commuting flags over one point -/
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

variable (U : ℕ → Stage)
    (π : ∀ k, ∀ hk : k < r+1, (U k).A.object ⟶ (V (Fin.succ ⟨k,hk⟩)).A.object)
    (L : HolBundle.Object (V 0).A 1)

abbrev Upper := ∀ k, k < r+1 →
  Cut (transforms V U L k) (transforms V U L (k+1)) (k+1)

def projection : ∀ k, ∀ hk : k < r+2,
    (transforms V U L k).A.object ⟶ (V ⟨k,hk⟩).A.object
  | 0, _ => 𝟙 _
  | k+1, hk => π k (Nat.lt_of_succ_lt_succ hk)

def Squares (D : Upper V U L) : Prop :=
  ∀ k, ∀ hk : k < r+1, (D k hk).i ≫ π k hk =
    projection V U π L k (Nat.lt_succ_of_lt hk) ≫ (cuts ⟨k,hk⟩).i

theorem commutes {D : Upper V U L} (h : Squares V cuts U π L D)
    (k : ℕ) (hk : k ≤ r+1) :
    (Flag.ofCuts (transforms V U L) D).inclusion k hk ≫
      projection V U π L k (Nat.lt_succ_of_le hk) =
    incl V cuts k (Nat.lt_succ_of_le hk) := by
  induction k with
  | zero =>
    change (𝟙 (V 0).A.object) ≫ 𝟙 _ = 𝟙 _
    rw [Category.id_comp]
  | succ k ih =>
    let G := Flag.ofCuts (transforms V U L) D
    change (G.inclusion k (Nat.le_of_succ_le hk) ≫ (D k hk).i) ≫ π k hk =
      incl V cuts k _ ≫ (cuts ⟨k,hk⟩).i
    rw [Category.assoc,h k hk,← Category.assoc]
    exact congrArg (· ≫ (cuts ⟨k,hk⟩).i) (ih _)

variable [∀ j, T2Space (V j).X] [∀ j, CompactSpace (V j).X]
    [SecondCountableTopology (V 0).X] (q : (V 0).X)
    (c : Charts V cuts q)
    (w : ∀ k, ∀ hk : k < r+1, Realizes (V (Fin.succ ⟨k,hk⟩)) (c k hk) (U k) (π k hk))

attribute [local instance] CurveIndex.carrierCompact

include w in
theorem upper_flag (b : (V 0).A.Pure 1) :
    ∃ L : HolBundle.Object (V 0).A 1,
      Line.cl L = (show Picard.Classes (V 0).A.object from Line.cl (V 0).L) -
        pic (pointDivisor (V 0).A.manifold ((V 0).A.pure_iff.mpr b) q) ∧
      ∃ D : Upper V U L, Squares V cuts U π L D := by
  obtain ⟨M,hM,d,ed⟩ := Realizes.first (S := V 0) (cuts 0) q (w 0 (Nat.succ_pos _)) b
  have step (k : ℕ) (hk : k < r+1) :
      ∃ D : Cut (transforms V U M k) (transforms V U M (k+1)) (k+1),
        D.i ≫ π k hk =
          projection V U π M k (Nat.lt_succ_of_lt hk) ≫ (cuts ⟨k,hk⟩).i := by
    cases k with
    | zero =>
      refine ⟨d,?_⟩
      rw [projection,Category.id_comp]
      exact ed
    | succ k =>
      exact Realizes.next (cuts ⟨k+1,hk⟩) (w k (Nat.lt_of_succ_lt hk))
        (w (k+1) hk) (marked_next V cuts q k hk)
  choose D hD using step
  exact ⟨M,hM,D,hD⟩

end Down

end
end KT3.CI.DP
#print axioms KT3.CI.DP.Down.commutes
#print axioms KT3.CI.DP.Down.upper_flag
