import Corollary13Projective
import DPKPSurface

/-! # §2.2 and Corollary 1.3 from the polarization on a del Pezzo surface -/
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

open ComplexTangent
open scoped LinearAlgebra.Projectivization

/-- For a surface the complete pencil and a dense open family giving
Corollary 1.3 are obtained without any condition on the base scheme. -/
theorem corollary_1_3_surface (b : T.A.Pure 2) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = Line.cl T.L)
    (hd : DP.Degree.top (S := T) b = 1) :
    ∃ s : Fin (2) → sec T.L.sheaf ⊤, Complete s ∧
      ∃ Ω : Set (Fin (1) → ℙ ℂ (H (2))), IsOpen Ω ∧ Dense Ω ∧ Ω.Nonempty ∧
        ∀ P ∈ Ω, ∀ (A : Fin (1) → H (2)) (ha : ∀ i, A i ≠ 0),
          (∀ i, Projectivization.mk ℂ (A i) (ha i) = P i) →
            (∀ i, combine s A i ≠ 0) ∧ SelectedCurve b (combine s A) :=
  corollary_1_3_projective (T := T) (r := 0) b hm hp (by simpa using he) hd
    (Hilbert.point_surface b hm hp he hd)

variable (b : T.A.Pure (r+2)) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = (r+1) • Line.cl T.L)
    (hd : DP.Degree.top (S := T) b = 1)

include hm hp he hd in
/-- In higher dimensions only the equations after the first pair
still require a cancellation hypothesis for one ordered basis. -/
theorem corollary_1_3_of_later_cuts (h : ∃ s : Fin (r+2) → sec T.L.sheaf ⊤,
    Complete s ∧ Hilbert.LaterCuts s) :
    ∃ s : Fin (r+2) → sec T.L.sheaf ⊤, Complete s ∧
      ∃ Ω : Set (Fin (r+1) → ℙ ℂ (H (r+2))), IsOpen Ω ∧ Dense Ω ∧ Ω.Nonempty ∧
        ∀ P ∈ Ω, ∀ (A : Fin (r+1) → H (r+2)) (ha : ∀ i, A i ≠ 0),
          (∀ i, Projectivization.mk ℂ (A i) (ha i) = P i) →
            (∀ i, combine s A i ≠ 0) ∧ SelectedCurve b (combine s A) := by
  obtain ⟨s,hc,hs⟩ := h
  exact corollary_1_3_projective b hm hp he hd (Hilbert.point_of_later b hm hp he hd s hc hs)

end
end KT3.CI
#print axioms KT3.CI.corollary_1_3_surface
#print axioms KT3.CI.corollary_1_3_of_later_cuts
