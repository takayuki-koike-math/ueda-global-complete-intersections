import JetVectorIdeal

/-! # Lemma 2.4 in local analytic rings, including the empty truncation -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.VectorJet
noncomputable section
open KT3.JetEquations
variable {Y : TopCat.{0}} {J ι : Type} [Fintype ι] [Nonempty ι]
    {U : J → Opens Y} {A : Atlas Y} {N : Edges U Torus} {j k : J} {p : Y}
    {m d : ℕ}

open KT3.SerreRestriction.StepTwo.ProductCover KT3.FlatPicard
variable {B : Coordinates N ι} {V : J → Opens Y}
  (small : ∀ j, closure (V j : Set Y) ⊆ (U j : Set Y))

omit [Nonempty ι] in
theorem HolChanges.restrictTo (h : HolChanges A B) : HolChanges A (B.restrictTo small) where
  base_zero j k p hj hk := h.base_zero j k p (base_sub small j hj) (base_sub small k hk)
  normal_zero j k p hj hk := h.normal_zero j k p (base_sub small j hj) (base_sub small k hk)
  analytic j k p hj hk := h.analytic j k p (base_sub small j hj) (base_sub small k hk)

omit [Nonempty ι] in
theorem initial_stage {F : Coefficients U ι} {u : System J ι Y}
    (h : OpenStage A B F 0 u) (j : J) :
    ∃ W : Set (Y × (ι → ℂ)), IsOpen W ∧ (∀ p, (p,0) ∈ W ↔ p ∈ U j) ∧
      ∀ q ∈ W, u j q.1 q.2 = q.2 := by
  obtain ⟨W,ho,he,hi⟩ := h.2 j
  refine ⟨W,ho,he,fun q hq => ?_⟩
  simpa only [empty_sum] using (hi q hq).2.2.2.1

variable [CompactSpace Y] [ConnectedSpace Y]
    (D : HolomorphicCoordinates A N ι)
    (cov : iSup U = ⊤) (cl : Cech.Closed N)
    (L : HolBundle.Object A 1) (hz : sheafI A.object (Cech.classOf cov N cl) = Line.cl L)
    (nt : Nontorsion L)

include hz nt in
theorem lemma_2_4_ideal (h : IdealInfinite A D.coordinates) :
    (∃! F, Formal A D.coordinates F) ∧
      ∀ F, Formal A D.coordinates F → IdealStages A D.coordinates F := by
  obtain ⟨ex,comp⟩ := lemma_2_4_vector cov cl L hz nt ((ideal_infinite_iff D.hol).mp h)
  exact ⟨ex,fun F hF => (comp F hF).ideal D.hol⟩

include hz nt in
theorem lemma_2_4_ideal_extended (cov' : iSup V = ⊤) (h : IdealInfinite A D.coordinates) :
    let B := D.coordinates.restrictTo small
    (∃! F, Formal A B F) ∧ ∀ F, Formal A B F → IdealStages A B F ∧ ∀ d, Extends A F d := by
  obtain ⟨ex,comp⟩ := lemma_2_4 small cov cov' cl L hz nt ((ideal_infinite_iff D.hol).mp h)
  refine ⟨ex,?_⟩
  intro F hF
  obtain ⟨hc,he⟩ := comp F hF
  exact ⟨hc.ideal (D.hol.restrictTo small),he⟩

end
end KT3.VectorJet
#print axioms KT3.VectorJet.HolChanges.restrictTo
#print axioms KT3.VectorJet.initial_stage
#print axioms KT3.VectorJet.lemma_2_4_ideal
#print axioms KT3.VectorJet.lemma_2_4_ideal_extended
