import DPCommutingFlag

/-! # The del Pezzo conclusion from the original flag, with Kähler metrics upstairs -/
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

attribute [local instance] CurveIndex.carrierCompact

variable [∀ j, T2Space (V j).X] [∀ j, CompactSpace (V j).X]
    [SecondCountableTopology (V 0).X] [ConnectedSpace (V 0).X]
    [ConnectedSpace (V (Fin.last (r+1))).X]
    (b : ∀ j, (V j).A.Pure (j.val+1))
    {m : ℕ} (hm : 0 < m) (hp : VeryAmple (Line.power (V (Fin.last (r+1))).L m))
    (he : -Line.cl (Tangent.canonical (b (Fin.last (r+1)))) =
      (r+1) • Line.cl (V (Fin.last (r+1))).L)
    (hd : algebraicDegree (b 0) (Line.cl (V 0).L) = 1)
    (q : (V 0).X) (c : Charts V cuts q)

abbrev top := c r (Nat.lt_succ_self _)

def HasSemipositive (S : Stage) (n : ℕ) : Prop :=
  ∀ b : S.A.Pure n, ∃ g : (inverseCanonical b).data.Metric,
    ∀ x, (centralCurvature g b x).PosSemidef

theorem hasSemipositive_of_index {S : Stage} {n l : ℕ} (b : S.A.Pure n) (h : n = l)
    (hg : ∃ g : (inverseCanonical b).data.Metric,
      ∀ x, (centralCurvature g b x).PosSemidef) : HasSemipositive S l := by
  subst l
  exact fun _ => hg

abbrev KahlerAbove := ∀ k, ∀ hk : k < r+1,
  ∃ g : Fundamental.Metric ((c k hk).pure (b (Fin.succ ⟨k,hk⟩))), g.Kahler

include hm hp he hd

theorem from_downstairs (hk : KahlerAbove V cuts b q c)
    (bx : (V (Fin.last (r+1))).A.Pure (1+(r+1)))
    {s : Fin (r+1) → sec (V (Fin.last (r+1))).L.sheaf ⊤}
    (tr : IsTransverse (curve V cuts) bx s) (hz : NoOtherZeros (curve V cuts) s) :
    HasSemipositive (pointStage (V (Fin.last (r+1))) (top V cuts q c)) (r+2) := by
  obtain ⟨U,π,w⟩ := stages V cuts q c
  obtain ⟨L,ht,D,hD⟩ := upper_flag V cuts U π q c w (b 0)
  have hw := w r (Nat.lt_succ_self r)
  have hmodel (k : ℕ) (h : k < r+1) : PointModel (V (Fin.succ ⟨k,h⟩)) k (U k) :=
    (w k h).model (b _) (hk k h)
  let G := Flag.ofCuts (transforms V U L) D
  have hi : G.curve ≫ π r (Nat.lt_succ_self _) = curve V cuts :=
    commutes V cuts U π L hD (r+1) le_rfl
  have bz : (U r).A.Pure (1+(r+1)) := by
    rw [Nat.add_comm]
    exact (D r (Nat.lt_succ_self r)).large
  obtain ⟨t,ht',hz'⟩ := Realizes.tuple (q := q) (b 0)
    (incl_closed V cuts (r+1) (Nat.lt_succ_self _)) hw bx tr hz G.curve hi bz
  let : ConnectedSpace (V (Fin.succ ⟨r,Nat.lt_succ_self r⟩)).X :=
    inferInstanceAs (ConnectedSpace (V (Fin.last (r+1))).X)
  let : ConnectedSpace (U r).X := hw.connected
  have ha := hasSemipositive_of_index (S := U r) bz (Nat.add_comm 1 (r+1))
    (del_pezzo_of_transforms V b cuts hm hp he U hmodel q L hd ht D bz ht' hz')
  exact hw.eq_stage ▸ ha

end Down

end
end KT3.CI.DP
#print axioms KT3.CI.DP.Down.hasSemipositive_of_index
#print axioms KT3.CI.DP.Down.from_downstairs
