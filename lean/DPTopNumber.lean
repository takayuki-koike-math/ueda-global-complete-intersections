import DPFromCurveDegree
import DPDegreeTop

/-! # The top Chern number through the smooth polarization flag -/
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

variable [∀ j, T2Space (V j).X] [∀ j, CompactSpace (V j).X]
    [∀ j, SecondCountableTopology (V j).X] [∀ j, ConnectedSpace (V j).X]
    (b : ∀ j, (V j).A.Pure (j.val+1))

attribute [local instance] CurveIndex.carrierCompact
include cuts

theorem integral_on_flag (j : Fin (r+2)) :
    Degree.top (S := V j) (b j) = (algebraicDegree (b 0) (Line.cl (V 0).L) : ℂ) := by
  induction j using Fin.induction with
  | zero => exact Degree.curve (S := V 0) (b 0)
  | succ j ih => exact (Degree.step (cuts j)).trans ih

theorem degree_one
    (h : Degree.top (S := V (Fin.last (r+1))) (b (Fin.last (r+1))) = 1) :
    algebraicDegree (b 0) (Line.cl (V 0).L) = 1 := by
  rw [integral_on_flag V cuts b] at h
  exact_mod_cast h

/-- Corollary 1.3 after choosing the smooth connected transverse
polarization flag as in Section 2.1. The numerical hypothesis is the
top integral of the polarization on the original manifold. -/
theorem from_top_number
    {m : ℕ} (hm : 0 < m) (hp : VeryAmple (Line.power (V (Fin.last (r+1))).L m))
    (he : -Line.cl (Tangent.canonical (b (Fin.last (r+1)))) =
      (r+1) • Line.cl (V (Fin.last (r+1))).L)
    (hd : Degree.top (S := V (Fin.last (r+1))) (b (Fin.last (r+1))) = 1)
    (q : (V 0).X) (d : CenterAt V cuts q) :
    ∃ g : (inverseCanonical (d.pure (b (Fin.last (r+1))))).data.Metric,
      ∀ x, (centralCurvature g (d.pure (b (Fin.last (r+1)))) x).PosSemidef :=
  from_curve_degree V cuts b hm hp he (degree_one V cuts b hd) q d

end Down

end
end KT3.CI.DP
#print axioms KT3.CI.DP.Down.integral_on_flag
#print axioms KT3.CI.DP.Down.degree_one
#print axioms KT3.CI.DP.Down.from_top_number
