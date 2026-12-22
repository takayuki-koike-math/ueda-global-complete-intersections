import DPKPElliptic
import DPKPCut
import DPTopNumber
import DPLowerLift

/-! # §2.2. The degree-one base point along the smooth flag of polarizations -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent HolBundle
open Descent Descent.Frame AnalyticGeometry CurveIndex Cartier Cartier.Twist Principal
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext CurveIndex.carrierCompact
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down.Bertini
noncomputable section

open KodairaEmbedding

variable {r : ℕ} (V : Fin (r+2) → Stage)
    (cuts : ∀ j : Fin (r+1), Cut (V j.castSucc) (V j.succ) (j.val+1))
    [∀ j, T2Space (V j).X] [∀ j, CompactSpace (V j).X]
    [∀ j, SecondCountableTopology (V j).X] [∀ j, ConnectedSpace (V j).X]
    (b : ∀ j, (V j).A.Pure (j.val+1))

include cuts in
/-- Adjunction and the top intersection number give a degree-one line on
the elliptic curve. Kodaira vanishing lifts the base-point statement
through each cut to the original manifold. -/
theorem point_of_flag (g : (V (Fin.last (r+1))).L.data.Metric) (hg : g.IsPositive)
    (he : -Line.cl (Tangent.canonical (b (Fin.last (r+1)))) =
      (r+1) • Line.cl (V (Fin.last (r+1))).L)
    (hd : Degree.top (S := V (Fin.last (r+1))) (b (Fin.last (r+1))) = 1) :
    PointCondition (b (Fin.last (r+1))) := by
  have hv := vanishing_of_polarization V cuts b g hg he
  suffices ∀ j : Fin (r+2), PointCondition (b j) from this (Fin.last _)
  intro j
  induction j using Fin.induction with
  | zero =>
    exact point_of_elliptic (b 0) (genus_of_flag V b cuts he) (degree_one V cuts b hd)
  | succ j ih => exact point_step (cuts j) (hv j) ih

end
end KT3.CI.DP.Down.Bertini
#print axioms KT3.CI.DP.Down.Bertini.point_of_flag
