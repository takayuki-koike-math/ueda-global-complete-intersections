import DelPezzoTransforms

/-! # Lemma 5.2 and Proposition 5.3 for the point blow-ups in the flag -/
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


attribute [local instance] CurveIndex.carrierCompact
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
    (q : (V 0).X) (L : HolBundle.Object (V 0).A 1)
    (hd : algebraicDegree (b 0) (Line.cl (V 0).L) = 1)
    (ht : Line.cl L = (show Picard.Classes (V 0).A.object from Line.cl (V 0).L) -
      pic (pointDivisor (V 0).A.manifold ((V 0).A.pure_iff.mpr (b 0)) q))
    (upper : ∀ k, k < r+1 → Cut (transforms V U L k) (transforms V U L (k+1)) (k+1))
    {ℓ : ℕ} (ho : ℓ = addOrderOf (Line.cl L))

include hm hp he cuts models hd ht upper ho

local notation "Z" => Flag.ofCuts (transforms V U L) upper

/-- For every stage above the curve, including the end cases a = 0 and a = ℓ-1. -/
theorem lemma_5_2 {a k : ℕ} (ha : a < ℓ) (hk : k < r+1) :
    Subsingleton ((U k).H1 a) := by
  choose D _ using realized_levels V b cuts hm hp he U models
  let : T2Space ((Z).level 0).X := inferInstanceAs (T2Space (V 0).X)
  let : SecondCountableTopology ((Z).level 0).X := inferInstanceAs (SecondCountableTopology (V 0).X)
  let : CompactSpace ((Z).level 0).X := inferInstanceAs (CompactSpace (V 0).X)
  let : ConnectedSpace ((Z).level 0).X := inferInstanceAs (ConnectedSpace (V 0).X)
  have hg := genus_of_flag V b cuts he
  have hf := degree_zero_flat (b 0) L (point_twist_degree (b 0) L (V 0).L q hd ht)
  exact (Z).flag_vanishing (b 0) (elliptic_canonical (b 0) hg) hf
    (fun i hi => (D i hi).input (by omega)) ho ha hk

theorem proposition_5_3 (hℓ : 0 < ℓ)
    (bx : (U r).A.Pure (1+(r+1)))
    {s : Fin (r+1) → sec (U r).L.sheaf ⊤}
    (tr : IsTransverse (Z).curve bx s) (hz : NoOtherZeros (Z).curve s) :
    Cartan.GlobalGeneration ((U r).M ℓ) ∧ RootFrames (Z).curve (U r).L ℓ ∧
      FlatNear (Z).curve (U r).L.sheaf ∧ InfiniteType (Z).curve s := by
  choose D _ using realized_levels V b cuts hm hp he U models
  let : T2Space ((Z).level 0).X := inferInstanceAs (T2Space (V 0).X)
  let : SecondCountableTopology ((Z).level 0).X := inferInstanceAs (SecondCountableTopology (V 0).X)
  let : CompactSpace ((Z).level 0).X := inferInstanceAs (CompactSpace (V 0).X)
  let : ConnectedSpace ((Z).level 0).X := inferInstanceAs (ConnectedSpace (V 0).X)
  have hg := genus_of_flag V b cuts he
  have hf := degree_zero_flat (b 0) L (point_twist_degree (b 0) L (V 0).L q hd ht)
  exact (Z).torsion_of_order (b 0) (elliptic_canonical (b 0) hg) hf
    (fun i hi => (D i hi).input (by omega)) ho hℓ tr hz

end
end KT3.CI.DP
#print axioms KT3.CI.DP.lemma_5_2
#print axioms KT3.CI.DP.proposition_5_3
