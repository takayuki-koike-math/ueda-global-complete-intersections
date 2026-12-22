import Corollary13
import DPBertiniReselect

/-! # Corollary 1.3 from the transverse curve in the statement -/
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

open DP DP.Down DP.Down.Bertini
variable {T : DP.Stage} [T2Space T.X] [CompactSpace T.X]
    [SecondCountableTopology T.X] [ConnectedSpace T.X] {r : ℕ}

variable (b : T.A.Pure (r+2)) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = (r+1) • Line.cl T.L)
    (hd : DP.Degree.top (S := T) b = 1)

include hm hp he hd in
/-- The curve is specified only by its original transverse equations.
All regularity and connectedness conditions for the intermediate sections are derived. -/
theorem corollary_1_3_of_curve
    (s : Fin (r+1) → sec T.L.sheaf ⊤)
    (h : ∀ x : T.X, (∀ j, x ∈ DP.Strict.zeroSet s j) →
      ∃ (W : Opens T.X) (a : Frame T.L.sheaf W), x ∈ W ∧
        Function.Surjective (fderiv ℂ (components s a ∘ (b.coord x).symm) (b.coord x x)))
    (q : T.X) (hq : ∀ j, q ∈ DP.Strict.zeroSet s j)
    (d : Center T.A q (r+1)) :
    ∃ g : (inverseCanonical (d.pure b)).data.Metric,
      ∀ x, (centralCurvature g (d.pure b) x).PosSemidef := by
  have ht : TransverseBase b s := by
    intro x hx
    obtain ⟨W,a,hw,ha⟩ := h x hx
    exact ⟨W,a,hw,fun _ => ha⟩
  obtain ⟨g,hg⟩ := positive_of_veryAmple_power T.L hm hp
  obtain ⟨t,hf,hc,e⟩ := reselect b s ht g hg
  have hq' : q ∈ partialZero t 0 := e.symm ▸ (show q ∈ partialZero s 0 from fun j _ => hq j)
  exact corollary_1_3 b hm hp he hd t hf hc q (fun j => hq' j (Nat.zero_le _)) d

end
end KT3.CI
#print axioms KT3.CI.corollary_1_3_of_curve
