import DPApplication
import DPModification

/-! # Section 5. The anticanonical metric from the geometric flag of Section 2.1 -/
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

theorem Modification.upper_kahler {S : Stage} {k l : ℕ} (D : Modification S k)
    (b : S.A.Pure l) (eq : k = l) : ∃ g : Fundamental.Metric b, g.Kahler := by
  subst l
  exact ⟨D.upperMetric,D.upperK⟩

variable {r : ℕ} (stages : ℕ → Stage)
    (cuts : ∀ k, k < r+1 → Cut (stages k) (stages (k+1)) (k+1))
    (D : ∀ k, k < r+1 → Modification (stages (k+1)) (k+2))

abbrev topModel := D r (Nat.lt_succ_self r)

attribute [local instance] CurveIndex.carrierCompact

/-- Input is the smooth flag after strict transform, with the curve data
and the three Picard identities of Section 2.1. No type condition, cohomology
vanishing or assumption on the order of the restriction is required. -/
theorem del_pezzo_of_flag
    [T2Space (stages 0).X] [SecondCountableTopology (stages 0).X]
    [CompactSpace (stages 0).X] [ConnectedSpace (stages 0).X]
    [ConnectedSpace (stages (r+1)).X]
    (b : (stages 0).A.Pure 1)
    (bx : (stages (r+1)).A.Pure (1+(r+1)))
    {s : Fin (r+1) → sec (stages (r+1)).L.sheaf ⊤}
    (tr : IsTransverse (Flag.ofCuts stages cuts).curve bx s)
    (hz : NoOtherZeros (Flag.ofCuts stages cuts).curve s)
    (hg : genus (stages 0).A = 1)
    (F₁ : HolBundle.Object (stages 0).A 1) (q : (stages 0).X)
    (hd : algebraicDegree b (Line.cl F₁) = 1)
    (ht : Line.cl (stages 0).L = (show Picard.Classes (stages 0).A.object from Line.cl F₁) -
      pic (pointDivisor (stages 0).A.manifold ((stages 0).A.pure_iff.mpr b) q))
    (F : HolBundle.Object (topModel stages D).B 1)
    (E : Picard.Classes (stages (r+1)).A.object)
    (hK : Line.cl (Tangent.canonical bx) =
      Intersection.restrictLine (Atlas.morphism (topModel stages D).proj)
        (Line.cl (Tangent.canonical (topModel stages D).dim)) + (r+1) • E)
    (hL : Line.cl (stages (r+1)).L =
      Intersection.restrictLine (Atlas.morphism (topModel stages D).proj) (Line.cl F) - E)
    (hF : -Line.cl (Tangent.canonical (topModel stages D).dim) = (r+1) • Line.cl F) :
    ∃ h : (inverseCanonical bx).data.Metric,
      ∀ x, (centralCurvature h bx x).PosSemidef := by
  let Z := Flag.ofCuts stages cuts
  let T := topModel stages D
  let : T2Space (Z.level 0).X := inferInstanceAs (T2Space (stages 0).X)
  let : SecondCountableTopology (Z.level 0).X := inferInstanceAs (SecondCountableTopology (stages 0).X)
  let : CompactSpace (Z.level 0).X := inferInstanceAs (CompactSpace (stages 0).X)
  let : ConnectedSpace (Z.level 0).X := inferInstanceAs (ConnectedSpace (stages 0).X)
  let : ConnectedSpace (Z.level (r+1)).X := inferInstanceAs (ConnectedSpace (stages (r+1)).X)
  let : CompactSpace (Z.level (r+1)).X := T.upComp
  let : T2Space (Z.level (r+1)).X := T.upT2
  let : SecondCountableTopology (Z.level (r+1)).X := (cuts r (Nat.lt_succ_self r)).countable
  have hc := Flag.ofCuts_compatible stages cuts
  have h0 := point_twist_degree b (stages 0).L F₁ q hd ht
  have he := anticanonical_class (Atlas.morphism T.proj) (Tangent.canonical bx)
    (stages (r+1)).L (Tangent.canonical T.dim) F E hK hL hF
  obtain ⟨gx,hx⟩ := T.upper_kahler bx (by omega)
  obtain ⟨h,hn,_⟩ := Z.metric_of_flag b bx hc tr hz hg h0
    (fun k hk => (D k hk).input (by omega)) gx hx he
  exact ⟨h,hn⟩

end
end KT3.CI.DP
#print axioms KT3.CI.DP.Modification.upper_kahler
#print axioms KT3.CI.DP.del_pezzo_of_flag
