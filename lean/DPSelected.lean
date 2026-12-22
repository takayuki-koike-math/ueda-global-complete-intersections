import DPLowerFromMembers
import DPSelectedNumber

/-! # Corollary 1.3 from the selected general members in the original linear system -/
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

variable {T : Stage} [T2Space T.X] [CompactSpace T.X]
    [SecondCountableTopology T.X] [ConnectedSpace T.X] {r : ℕ}
    {s : Fin (r+1) → sec T.L.sheaf ⊤} (P : Selected s) (b : T.A.Pure (r+2))

/-- The original numerical conditions and the choice of smooth connected
successive transverse intersections in Section 2.1. The output metric is
on the actual anticanonical bundle of the specified point blow-up. -/
theorem del_pezzo_of_members (tr : P.Transverse b) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = (r+1) • Line.cl T.L)
    (hd : Degree.top (S := T) b = 1)
    (q : T.X) (hq : ∀ j, q ∈ Strict.zeroSet s j)
    (d : Center T.A q (r+1)) :
    ∃ g : (inverseCanonical (d.pure b)).data.Metric,
      ∀ x, (centralCurvature g (d.pure b) x).PosSemidef :=
  from_members P b tr hm hp he (P.degree_one b tr hd) q hq d

end Down

end
end KT3.CI.DP
#print axioms KT3.CI.DP.Down.del_pezzo_of_members
