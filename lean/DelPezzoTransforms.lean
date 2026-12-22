import DPPositiveModel
import DPPositiveFlag
import ANNS.ChapterIII.KodairaEmbeddingTheorem

/-! # Corollary 1.3 from the smooth flags in Sections 2.2 and 5 -/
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


variable {r : ℕ} (V : Fin (r+2) → Stage)
    (b : ∀ j, (V j).A.Pure (j.val+1))
    (cuts : ∀ j : Fin (r+1), Cut (V j.castSucc) (V j.succ) (j.val+1))
    [T2Space (V 0).X] [SecondCountableTopology (V 0).X]
    [CompactSpace (V 0).X] [ConnectedSpace (V 0).X]
    {m : ℕ} (hm : 0 < m) (hp : VeryAmple (Line.power (V (Fin.last (r+1))).L m))
    (he : -Line.cl (Tangent.canonical (b (Fin.last (r+1)))) =
      (r+1) • Line.cl (V (Fin.last (r+1))).L)
    (U : ℕ → Stage)
    (models : ∀ k, ∀ hk : k < r+1, PointModel (V (Fin.succ ⟨k,hk⟩)) k (U k))

theorem PointModel.compact {W S : Stage} {k : ℕ} (P : PointModel W k S) :
    CompactSpace W.X := by
  cases P
  infer_instance

include hm hp he cuts models in
omit [T2Space (V 0).X] [SecondCountableTopology (V 0).X] [CompactSpace (V 0).X] in
theorem realized_levels (k : ℕ) (hk : k < r+1) :
    ∃ D : Modification (U k) (k+2),
      Line.cl (Line.dual (Tangent.canonical D.up)) = Line.cl (Line.power (U k).L (k+1)) := by
  let j := Fin.succ (⟨k,hk⟩ : Fin (r+1))
  let : T2Space (V (Fin.last (r+1))).X := (cuts (Fin.last r)).t2
  let : CompactSpace (V (Fin.last (r+1))).X := (models r (Nat.lt_succ_self r)).compact
  obtain ⟨a,ha⟩ := positive_of_veryAmple_power (V (Fin.last (r+1))).L hm hp
  obtain ⟨g,hg⟩ := descend_positive V cuts a ha j
  exact (models k hk).realize (b j) g hg (descend_index V b cuts he j)

/-- Use the original curve for the first stage, with its point twist. -/
abbrev transforms (L : HolBundle.Object (V 0).A 1) : ℕ → Stage
  | 0 => ⟨(V 0).X,(V 0).A,L⟩
  | k+1 => U k

attribute [local instance] CurveIndex.carrierCompact
include hm hp he cuts models

/-- Start after the geometric choices of Section 2.2. The degree on the
curve, the transverse strict-transform sections, and the smooth flags
are supplied. The genus, lower anticanonical indices, blow-up formula,
and both cases of Section 5 are obtained within this proof chain. -/
theorem del_pezzo_of_transforms [ConnectedSpace (U r).X]
    (q : (V 0).X) (L : HolBundle.Object (V 0).A 1)
    (hd : algebraicDegree (b 0) (Line.cl (V 0).L) = 1)
    (ht : Line.cl L = (show Picard.Classes (V 0).A.object from Line.cl (V 0).L) -
      pic (pointDivisor (V 0).A.manifold ((V 0).A.pure_iff.mpr (b 0)) q))
    (upper : ∀ k, k < r+1 → Cut (transforms V U L k) (transforms V U L (k+1)) (k+1))
    (bx : (U r).A.Pure (1+(r+1)))
    {s : Fin (r+1) → sec (U r).L.sheaf ⊤}
    (tr : IsTransverse (Flag.ofCuts (transforms V U L) upper).curve bx s)
    (hz : NoOtherZeros (Flag.ofCuts (transforms V U L) upper).curve s) :
    ∃ g : (inverseCanonical bx).data.Metric,
      ∀ x, (centralCurvature g bx x).PosSemidef := by
  choose D hD using realized_levels V b cuts hm hp he U models
  let Z := Flag.ofCuts (transforms V U L) upper
  let T := D r (Nat.lt_succ_self r)
  let : T2Space (Z.level 0).X := inferInstanceAs (T2Space (V 0).X)
  let : SecondCountableTopology (Z.level 0).X := inferInstanceAs (SecondCountableTopology (V 0).X)
  let : CompactSpace (Z.level 0).X := inferInstanceAs (CompactSpace (V 0).X)
  let : ConnectedSpace (Z.level 0).X := inferInstanceAs (ConnectedSpace (V 0).X)
  let : ConnectedSpace (Z.level (r+1)).X := inferInstanceAs (ConnectedSpace (U r).X)
  let : CompactSpace (Z.level (r+1)).X := T.upComp
  let : T2Space (Z.level (r+1)).X := T.upT2
  let : SecondCountableTopology (Z.level (r+1)).X := (upper r (Nat.lt_succ_self r)).countable
  have hg := genus_of_flag V b cuts he
  have hc := Flag.ofCuts_compatible (transforms V U L) upper
  have h0 := point_twist_degree (b 0) L (V 0).L q hd ht
  have hi := T.reindex bx (by omega) (hD r (Nat.lt_succ_self r))
  obtain ⟨gx,hx⟩ := T.upper_kahler bx (by omega)
  obtain ⟨g,hn,_⟩ := Z.metric_of_flag (b 0) bx hc tr hz hg h0
    (fun k hk => (D k hk).input (by omega)) gx hx hi
  exact ⟨g,hn⟩

end
end KT3.CI.DP
#print axioms KT3.CI.DP.PointModel.compact
#print axioms KT3.CI.DP.realized_levels
#print axioms KT3.CI.DP.del_pezzo_of_transforms
