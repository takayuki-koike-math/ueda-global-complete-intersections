import Corollary13General
import DPBertiniPoint

/-! # Selection in the complete linear system in §2.1 -/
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

open HolBundle.Presentation HolBundle.Presentation.Hodge

/-- A basis of the full section space, with an open dense set of matrices
choosing suitable members in that basis. Openness refers to complex topology. -/
def GeneralSelection : Prop :=
  ∃ s : Fin (r+2) → sec T.L.sheaf ⊤, Complete s ∧ IsOpen (general b s) ∧ Dense (general b s) ∧
    ∀ A ∈ general b s, SelectedCurve b (combine s A)

include hm hp he hd

/-- Uses only the base-point statement of Kuznetsov–Prokhorov, Proposition 2.2(ii),
as input at this stage. DPTAll supplies it. The number of sections follows from the isolated fibre. -/
theorem corollary_1_3_selection (h : PointCondition b) : GeneralSelection b := by
  obtain ⟨s,hc,hs⟩ := h.system b
  exact ⟨s,hc,corollary_1_3_general b hm hp he hd s hs⟩

theorem corollary_1_3_exists (h : PointCondition b) :
    ∃ t : Fin (r+1) → sec T.L.sheaf ⊤, SelectedCurve b t := by
  obtain ⟨s,_,_,hD,hs⟩ := corollary_1_3_selection b hm hp he hd h
  obtain ⟨A,hA⟩ := hD.nonempty
  exact ⟨_,hs A hA⟩

/-- Alternative numerical input. Here any base locus is allowed, provided
each nonzero section is smooth at every base point. -/
theorem selection_of_polynomial (hP : DP.Hilbert.PolynomialComparison (T := T) b)
    (hs : ∀ x : T.X, Base T x → Simple b x) : GeneralSelection b := by
  obtain ⟨s,hc⟩ := DP.Hilbert.sections (T := T) b hm hp he hd hP
  exact ⟨s,hc,corollary_1_3_general b hm hp he hd s (Complete.transverse hc b hs)⟩

end
end KT3.CI
#print axioms KT3.CI.corollary_1_3_selection
#print axioms KT3.CI.corollary_1_3_exists
#print axioms KT3.CI.selection_of_polynomial
