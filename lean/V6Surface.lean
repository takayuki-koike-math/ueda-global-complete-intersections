import V6SurfaceCenters
import V6SurfaceCurve
import DPTAll
import DPBertiniFlag

/-! # §2.1. Example 2.1

The surface and its presentation over the plane are given. The del Pezzo
numerical and positivity assumptions are used directly. General position
of the eight points is needed for that setup and is not used a second
time in computing the ninth center.
-/
open CategoryTheory TopologicalSpace Filter Set
open scoped Topology Classical ContDiff
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open HolBundle AnalyticGeometry PointBlowup
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7300
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 175000
set_option synthInstance.maxSize 65536

namespace KT3.CI
noncomputable section

open Descent Descent.Frame DP DP.Down DP.Down.Bertini DP.Surface KodairaEmbedding
variable {T : DP.Stage} [T2Space T.X] [CompactSpace T.X]
    [SecondCountableTopology T.X] [ConnectedSpace T.X]
    (b : T.A.Pure 2) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = (1 : ℕ) • Line.cl T.L)
    (hd : DP.Degree.top (S := T) b = 1)

include he in
omit [CompactSpace T.X] [SecondCountableTopology T.X] [ConnectedSpace T.X] in
theorem DP.Surface.corrected_line {q : T.X} (d : Center T.A q 1) :
    HolBundle.Isomorphic (Line.dual (Tangent.canonical (d.pure b))) (Blow.corrected d T.L) := by
  have e := Blow.anticanonical d b T.L he
  rw [Line.power_class,one_smul] at e
  exact (Line.eq_iff _ _).mp e

include hm hp he hd in
/-- The eighth-to-ninth blow-up over the projective plane. The conclusions
hold for every transverse member and every point of it off the exceptional
curves. The first existence assertion supplies such members from §2.1. -/
theorem example_2_1 {π : T.A.object ⟶ plane.object} {Z : Set Plane}
    (h : AtPoints T.A π Z) (hc : Z.ncard = 8) :
    HolBundle.Isomorphic (Line.dual (Tangent.canonical b)) T.L ∧
    (∃ s : Fin 1 → sec T.L.sheaf ⊤, FullRank s b) ∧
    ∃ e : Z → Direction 1 → T.X, Exceptional T.A π Z e ∧
      ∀ s : Fin 1 → sec T.L.sheaf ⊤, FullRank s b →
        AnticanonicalCurve (T := T) b (Strict.zeroSet s 0) ∧
        ∀ q : Strict.zeroSet s 0, (∀ p, q.val ∉ range (e p)) →
          ∀ d : Center T.A q.val 1,
            let Z' := insert (π.val.base q.val) Z
            let ρ := d.morphism ≫ π
            π.val.base q.val ∉ Z ∧ Z'.ncard = 9 ∧ AtPoints d.atlas ρ Z' ∧
            Resolution.Steps ρ Z' 9 ∧ Modification.Over ρ Z' ∧
            (∃ f : Z' → Direction 1 → d.space, Exceptional d.atlas ρ Z' f) ∧
            HolBundle.Isomorphic (Line.dual (Tangent.canonical (d.pure b)))
              (Blow.corrected d T.L) := by
  obtain ⟨e,he'⟩ := h.curves
  refine ⟨anticanonical_line b he,?_,e,he',fun s hs => ⟨anticanonical_curve b s hm hp he hs,?_⟩⟩
  · obtain ⟨s,_,ht⟩ := (Hilbert.point_of_numbers (T := T) (r := 0) b hm hp he hd).system b
    obtain ⟨A,hA⟩ := (general_members (r := 0) b s ht).2.nonempty
    exact ⟨combine s A,full_rank b s hA⟩
  · intro q hq d
    obtain ⟨hn,hc',h',hs',ho,hf⟩ := ninth h hc he' q.val hq d
    exact ⟨hn,hc',h',hs',ho,hf,corrected_line b he d⟩

end
end KT3.CI
#print axioms KT3.CI.DP.Surface.corrected_line
#print axioms KT3.CI.example_2_1
