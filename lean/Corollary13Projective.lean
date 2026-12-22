import Corollary13Selection
import DPBertiniScale
import DPGenericProjective

/-! # §2.2. Simultaneous choice in the product of projective linear systems -/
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


omit [CompactSpace T.X] [T2Space T.X] [ConnectedSpace T.X] [SecondCountableTopology T.X] in
theorem rank_of_representatives {s : Fin (r+2) → sec T.L.sheaf ⊤}
    {P : Fin (r+1) → ℙ ℂ (H (r+2))} (hP : P ∈ ProjectiveImage (general b s))
    (A : Fin (r+1) → H (r+2)) (ha : ∀ i, A i ≠ 0)
    (e : ∀ i, Projectivization.mk ℂ (A i) (ha i) = P i) : FullRank (combine s A) b := by
  obtain ⟨B,hB,hb,eb⟩ := hP
  obtain ⟨u,hu,he⟩ := row_scale hb ha (fun i => (eb i).trans (e i).symm)
  intro j x hx
  have hr : RegularAt b (combine s (rows _ j B)) x :=
    (Set.mem_iInter.mp hB.2 j : rows _ j B ∈ goodOn b s _ Set.univ) x trivial
  have h' : RegularAt b (combine s (rows _ j A)) x :=
    scale_regular (u := fun i => u (suffixIndex j i)) (fun i => hu _) (fun i => he _) hr
  obtain ⟨W,a,hw,hd⟩ := h'
  exact ⟨W,a,hw,hd ((suffix_zero (combine s A) j a hw).mp hx)⟩

include hm hp he hd in
/-- Choose a nonempty open dense subset of the product of complete linear systems.
For every tuple of projective points in this set and every choice of representatives,
the whole flag is smooth and connected and the conclusion holds for every q on C. -/
theorem corollary_1_3_projective (h : PointCondition b) :
    ∃ s : Fin (r+2) → sec T.L.sheaf ⊤, Complete s ∧
      ∃ Ω : Set (Fin (r+1) → ℙ ℂ (H (r+2))), IsOpen Ω ∧ Dense Ω ∧ Ω.Nonempty ∧
        ∀ P ∈ Ω, ∀ (A : Fin (r+1) → H (r+2)) (ha : ∀ i, A i ≠ 0),
          (∀ i, Projectivization.mk ℂ (A i) (ha i) = P i) →
            (∀ i, combine s A i ≠ 0) ∧ SelectedCurve b (combine s A) := by
  obtain ⟨s,hc,ho,hD,_⟩ := corollary_1_3_selection b hm hp he hd h
  refine ⟨s,hc,ProjectiveImage (general b s),projective_open ho,projective_dense hD,?_,?_⟩
  · obtain ⟨A,hA⟩ := hD.nonempty
    have ha : ∀ i, A i ≠ 0 := by
      intro i hi
      obtain ⟨v,hv⟩ := hA.1 (fun _ => 1)
      have hv' := congrFun hv i
      simp [applyMatrix_apply,hi] at hv'
    exact ⟨fun i => Projectivization.mk ℂ (A i) (ha i),A,hA,ha,fun _ => rfl⟩
  intro P hP A ha e
  exact ⟨fun i => hc.nonzero (ha i),
    selected_curve b hm hp he hd _ (rank_of_representatives b hP A ha e)⟩

end
end KT3.CI
#print axioms KT3.CI.rank_of_representatives
#print axioms KT3.CI.corollary_1_3_projective
