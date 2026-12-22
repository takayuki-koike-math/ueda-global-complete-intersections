import DPChosenTransforms

/-! # Corollary 1.3 for the original polarization and chosen members -/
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

namespace KT3.CI
noncomputable section


open CurveIndex Cartier Cartier.Twist Principal

open PointBlowup

open DP DP.Down
variable {T : DP.Stage} [T2Space T.X] [CompactSpace T.X]
    [SecondCountableTopology T.X] [ConnectedSpace T.X] {r : ℕ}

/-- Corollary 1.3. The members are listed in reverse cutting order.
The generality conditions are imposed on their partial intersections in T.
No flag or section on a blow-up is part of the input. -/
theorem corollary_1_3 (b : T.A.Pure (r+2))
    {m : ℕ} (hm : 0 < m) (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = (r+1) • Line.cl T.L)
    (hd : DP.Degree.top (S := T) b = 1)
    (s : Fin (r+1) → sec T.L.sheaf ⊤) (h : Down.FullRank s b)
    (hc : ∀ j : Fin (r+1), ConnectedSpace (Down.partialZero s j.val))
    (q : T.X) (hq : ∀ j, q ∈ DP.Strict.zeroSet s j)
    (d : Center T.A q (r+1)) :
    ∃ g : (inverseCanonical (d.pure b)).data.Metric,
      ∀ x, (centralCurvature g (d.pure b) x).PosSemidef := by
  have bt : T.A.Pure (1+(r+1)) := by
    rw [Nat.add_comm 1 (r+1)]
    exact b
  exact (h.selected hc).with_original b (h.transverse hc) bt (h.original hc bt)
    hm hp he hd q hq d

end
end KT3.CI
#print axioms KT3.CI.corollary_1_3
