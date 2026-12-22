import Corollary13Projective
import DPTAll

/-! # §2.1 and Corollary 1.3 from the polarization in every dimension -/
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

variable (b : T.A.Pure (r+2)) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = (r+1) • Line.cl T.L)
    (hd : DP.Degree.top (S := T) b = 1)

include hm hp he hd

/-- The projective family of §2.1. Openness and density are in the
complex topology. Every representative gives the asserted flag, and
the conclusion on the blow-up holds for every point of the curve. -/
theorem corollary_1_3_of_numbers :
    ∃ s : Fin (r+2) → sec T.L.sheaf ⊤, Complete s ∧
      ∃ Ω : Set (Fin (r+1) → ℙ ℂ (H (r+2))), IsOpen Ω ∧ Dense Ω ∧ Ω.Nonempty ∧
        ∀ P ∈ Ω, ∀ (A : Fin (r+1) → H (r+2)) (ha : ∀ i, A i ≠ 0),
          (∀ i, Projectivization.mk ℂ (A i) (ha i) = P i) →
            (∀ i, combine s A i ≠ 0) ∧ SelectedCurve b (combine s A) :=
  corollary_1_3_projective b hm hp he hd (Hilbert.point_of_numbers b hm hp he hd)

/-- Corollary 1.3 with the blow-up chart chosen from the atlas at q. -/
theorem corollary_1_3_complete :
    ∃ s : Fin (r+2) → sec T.L.sheaf ⊤, Complete s ∧
      ∃ Ω : Set (Fin (r+1) → ℙ ℂ (H (r+2))), IsOpen Ω ∧ Dense Ω ∧ Ω.Nonempty ∧
        ∀ P ∈ Ω, ∀ (A : Fin (r+1) → H (r+2)) (ha : ∀ i, A i ≠ 0),
          (∀ i, Projectivization.mk ℂ (A i) (ha i) = P i) →
            (∀ i, combine s A i ≠ 0) ∧ FullRank (combine s A) b ∧ Selected (combine s A) ∧
            (∃ q : T.X, ∀ j, q ∈ DP.Strict.zeroSet (combine s A) j) ∧
            ∀ q : T.X, (∀ j, q ∈ DP.Strict.zeroSet (combine s A) j) →
              ∃ g : (inverseCanonical ((Center.choose (n := r+1) (b q)).pure b)).data.Metric,
                ∀ x, (centralCurvature g ((Center.choose (n := r+1) (b q)).pure b) x).PosSemidef := by
  obtain ⟨s,hc,Ω,ho,hD,hne,hΩ⟩ := corollary_1_3_of_numbers b hm hp he hd
  refine ⟨s,hc,Ω,ho,hD,hne,fun P hP A ha hA => ?_⟩
  obtain ⟨hn,hf,hs,hq,h⟩ := hΩ P hP A ha hA
  exact ⟨hn,hf,hs,hq,fun q hq' => h q hq' (Center.choose (b q))⟩

end
end KT3.CI
#print axioms KT3.CI.corollary_1_3_of_numbers
#print axioms KT3.CI.corollary_1_3_complete
