import Corollary13KP
import DPTThreefold

/-! # §2.1 and Corollary 1.3 from the polarization on a del Pezzo threefold -/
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

/-- The smooth threefold case, starting only with the numerical
hypotheses and ampleness in §2.1. -/
theorem corollary_1_3_threefold (b : T.A.Pure 3) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = 2 • Line.cl T.L)
    (hd : DP.Degree.top (S := T) b = 1) :
    ∃ s : Fin 3 → sec T.L.sheaf ⊤, Complete s ∧
      ∃ Ω : Set (Fin 2 → ℙ ℂ (H 3)), IsOpen Ω ∧ Dense Ω ∧ Ω.Nonempty ∧
        ∀ P ∈ Ω, ∀ (A : Fin 2 → H 3) (ha : ∀ i, A i ≠ 0),
          (∀ i, Projectivization.mk ℂ (A i) (ha i) = P i) →
            (∀ i, combine s A i ≠ 0) ∧ SelectedCurve b (combine s A) :=
  corollary_1_3_projective (T := T) (r := 1) b hm hp he hd
    (Hilbert.point_threefold b hm hp he hd)

end
end KT3.CI
#print axioms KT3.CI.corollary_1_3_threefold
