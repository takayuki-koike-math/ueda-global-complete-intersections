import DPFromSections
import DPFlagResults

/-! # Vanishing and generation on the actual blow-ups of the original flag -/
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
    (b : ∀ j, (V j).A.Pure (j.val+1))
    {m : ℕ} (hm : 0 < m) (hp : VeryAmple (Line.power (V (Fin.last (r+1))).L m))
    (he : -Line.cl (Tangent.canonical (b (Fin.last (r+1)))) =
      (r+1) • Line.cl (V (Fin.last (r+1))).L)
    (hd : algebraicDegree (b 0) (Line.cl (V 0).L) = 1)
    (q : (V 0).X) (c : Charts V cuts q)
    {ℓ : ℕ}
    (ho : ℓ = addOrderOf ((show Picard.Classes (V 0).A.object from Line.cl (V 0).L) -
      pic (pointDivisor (V 0).A.manifold ((V 0).A.pure_iff.mpr (b 0)) q)))

include hm hp he hd ho

theorem flag_vanishing {a k : ℕ} (ha : a < ℓ) (hk : k < r+1) :
    Subsingleton ((pointStage (V (Fin.succ ⟨k,hk⟩)) (c k hk)).H1 a) := by
  obtain ⟨U,π,w⟩ := stages V cuts q c
  obtain ⟨L,ht,D,_⟩ := upper_flag V cuts U π q c w (b 0)
  have hm' (i : ℕ) (h : i < r+1) : PointModel (V (Fin.succ ⟨i,h⟩)) i (U i) :=
    (w i h).model (b _) (metrics V cuts b hm hp q c i h)
  have h := lemma_5_2 V b cuts hm hp he U hm' q L hd ht D
    (ho.trans (congrArg addOrderOf ht.symm)) ha hk
  exact (w k hk).eq_stage ▸ h

/-- The conclusion on a specified lifted curve and any transverse tuple
defining it, expressed on the given upper stage. -/
theorem generation_on_lift (hℓ : 0 < ℓ) (Z : Stage)
    (π' : Z.A.object ⟶ (V (Fin.last (r+1))).A.object)
    (w' : Realizes (V (Fin.last (r+1))) (top V cuts q c) Z π')
    (j : (V 0).A.object ⟶ Z.A.object) (hj : j ≫ π' = curve V cuts)
    (bz : Z.A.Pure (1+(r+1))) {t : Fin (r+1) → sec Z.L.sheaf ⊤}
    (tr : IsTransverse j bz t) (hz : NoOtherZeros j t) :
    Cartan.GlobalGeneration (Z.M ℓ) ∧ RootFrames j Z.L ℓ ∧
      FlatNear j Z.L.sheaf ∧ InfiniteType j t := by
  obtain ⟨U,π,w⟩ := stages V cuts q c
  obtain ⟨L,ht,D,hD⟩ := upper_flag V cuts U π q c w (b 0)
  have hm' (i : ℕ) (h : i < r+1) : PointModel (V (Fin.succ ⟨i,h⟩)) i (U i) :=
    (w i h).model (b _) (metrics V cuts b hm hp q c i h)
  let G := Flag.ofCuts (transforms V U L) D
  have eg : G.curve ≫ π r (Nat.lt_succ_self _) = curve V cuts :=
    commutes V cuts U π L hD (r+1) le_rfl
  have gen := proposition_5_3 V b cuts hm hp he U hm' q L hd ht D
    (ho.trans (congrArg addOrderOf ht.symm)) hℓ
  suffices aux : ∀ (A : Stage) (p : A.A.object ⟶ (V (Fin.last (r+1))).A.object)
      (_ : Realizes (V (Fin.last (r+1))) (top V cuts q c) A p)
      (l : (V 0).A.object ⟶ A.A.object) (_ : l ≫ p = curve V cuts),
      (∀ (b' : A.A.Pure (1+(r+1))) {s : Fin (r+1) → sec A.L.sheaf ⊤},
        IsTransverse l b' s → NoOtherZeros l s →
        Cartan.GlobalGeneration (A.M ℓ) ∧ RootFrames l A.L ℓ ∧
          FlatNear l A.L.sheaf ∧ InfiniteType l s) →
        Cartan.GlobalGeneration (Z.M ℓ) ∧ RootFrames j Z.L ℓ ∧
          FlatNear j Z.L.sheaf ∧ InfiniteType j t from
    aux (U r) (π r (Nat.lt_succ_self _)) (w r (Nat.lt_succ_self _)) G.curve eg gen
  intro A p u l el h
  cases w'
  cases u
  have e := Strict.unique_lift (top V cuts q c)
    (incl_closed V cuts (r+1) (Nat.lt_succ_self _)) (b 0) j l hj el
  subst l
  exact h bz tr hz

end Down

end
end KT3.CI.DP
#print axioms KT3.CI.DP.Down.flag_vanishing
#print axioms KT3.CI.DP.Down.generation_on_lift
