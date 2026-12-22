import DPFromSections
import DPLowerPolarized

/-! # Semipositivity from the original smooth polarization flag -/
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

theorem separated_levels (j : Fin (r+2)) (cuts : ∀ t : Fin (r+1),
    Cut (V t.castSucc) (V t.succ) (t.val+1)) : T2Space (V j).X := by
  induction j using Fin.cases with
  | zero =>
    let : T2Space (V (Fin.succ (0 : Fin (r+1)))).X := (cuts 0).t2
    have hi : Topology.IsClosedEmbedding (show (V 0).X → (V (Fin.succ (0 : Fin (r+1)))).X
        from (cuts 0).i.val.base) := (cuts 0).closed.closed
    exact hi.isEmbedding.t2Space
  | succ j => exact (cuts j).t2

theorem countable_levels (j : Fin (r+2)) (cuts : ∀ t : Fin (r+1),
    Cut (V t.castSucc) (V t.succ) (t.val+1)) : SecondCountableTopology (V j).X := by
  induction j using Fin.cases with
  | zero =>
    let : SecondCountableTopology (V (Fin.succ (0 : Fin (r+1)))).X := (cuts 0).countable
    have hi : Topology.IsClosedEmbedding (show (V 0).X → (V (Fin.succ (0 : Fin (r+1)))).X
        from (cuts 0).i.val.base) := (cuts 0).closed.closed
    exact hi.isEmbedding.secondCountableTopology
  | succ j => exact (cuts j).countable

attribute [local instance] CurveIndex.carrierCompact

variable [T2Space (V (Fin.last (r+1))).X] [CompactSpace (V (Fin.last (r+1))).X]
    [T2Space (V 0).X] [CompactSpace (V 0).X] [SecondCountableTopology (V 0).X]
    [ConnectedSpace (V 0).X]
    [ConnectedSpace (V (Fin.last (r+1))).X]
    (b : ∀ j, (V j).A.Pure (j.val+1))
    {m : ℕ} (hm : 0 < m) (hp : VeryAmple (Line.power (V (Fin.last (r+1))).L m))
    (he : -Line.cl (Tangent.canonical (b (Fin.last (r+1)))) =
      (r+1) • Line.cl (V (Fin.last (r+1))).L)
    (hd : algebraicDegree (b 0) (Line.cl (V 0).L) = 1)
    (q : (V 0).X)

include hm hp he hd

/-- No upper flag, section tuple, point twist, Kähler metric or type
hypothesis is required. Here the degree is measured on the original curve. -/
theorem from_curve_degree (d : CenterAt V cuts q) :
    ∃ g : (inverseCanonical (d.pure (b (Fin.last (r+1))))).data.Metric,
      ∀ x, (centralCurvature g (d.pure (b (Fin.last (r+1)))) x).PosSemidef := by
  let : ∀ j, T2Space (V j).X := fun j => by
    induction j using Fin.cases with
    | zero => infer_instance
    | succ j => exact (cuts j).t2
  let : ∀ j, CompactSpace (V j).X := fun j => by
    induction j using Fin.cases with
    | zero => infer_instance
    | succ j => exact compact_level V cuts j.succ
  obtain ⟨a,ha⟩ := positive_of_veryAmple_power (V (Fin.last (r+1))).L hm hp
  obtain ⟨P⟩ := sections_of_polarization V cuts b a ha he
  exact from_sections V cuts b hm hp he hd q P d

end Down

end
end KT3.CI.DP
#print axioms KT3.CI.DP.Down.separated_levels
#print axioms KT3.CI.DP.Down.countable_levels
#print axioms KT3.CI.DP.Down.from_curve_degree
