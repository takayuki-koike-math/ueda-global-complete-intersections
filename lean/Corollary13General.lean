import Corollary13Curve

/-! # The selected members, their curve and the anticanonical metric -/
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

/-- Conclusions of the flag selection and the application to every point on the curve. -/
def SelectedCurve (t : Fin (r+1) → sec T.L.sheaf ⊤) : Prop :=
  FullRank t b ∧ Selected t ∧ (∃ q : T.X, ∀ j, q ∈ DP.Strict.zeroSet t j) ∧
  ∀ q : T.X, (∀ j, q ∈ DP.Strict.zeroSet t j) → ∀ d : Center T.A q (r+1),
    ∃ g : (inverseCanonical (d.pure b)).data.Metric,
      ∀ x, (centralCurvature g (d.pure b) x).PosSemidef

include hm hp he hd in
theorem selected_curve (t : Fin (r+1) → sec T.L.sheaf ⊤)
    (h : FullRank t b) : SelectedCurve b t := by
  obtain ⟨g,hg⟩ := positive_of_veryAmple_power T.L hm hp
  have hc := h.connected g hg
  exact ⟨h,h.selected hc,h.common_zero g hg,corollary_1_3 b hm hp he hd t h hc⟩

include hm hp he hd in
theorem corollary_1_3_general (s : Fin (r+2) → sec T.L.sheaf ⊤)
    (h : TransverseBase b s) :
    IsOpen (general b s) ∧ Dense (general b s) ∧
      ∀ A ∈ general b s, SelectedCurve b (combine s A) := by
  obtain ⟨ho,hD⟩ := general_members b s h
  exact ⟨ho,hD,fun _ hA => selected_curve b hm hp he hd _ (full_rank b s hA)⟩

end
end KT3.CI
#print axioms KT3.CI.selected_curve
#print axioms KT3.CI.corollary_1_3_general
