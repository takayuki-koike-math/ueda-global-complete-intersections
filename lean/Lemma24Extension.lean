import Lemma24Vector
import JetShrinkCech

/-! # Lemma 2.4 after restriction from the larger coordinate domains -/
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

def Coordinates.restrictTo (B : Coordinates N ι)
    (small : ∀ j, closure (V j : Set Y) ⊆ (U j : Set Y)) :
    Coordinates (shrinkEdges small N) ι where
  base := B.base
  normal := B.normal
  along j k p hj hk := B.along j k p (base_sub small j hj) (base_sub small k hk)
  bound j k p hj hk := B.bound j k p (base_sub small j hj) (base_sub small k hk)
  first j k p hj hk v := by
    rw [shrink_transition small N hj hk]
    exact B.first j k p (base_sub small j hj) (base_sub small k hk) v

omit [Nonempty ι] in
theorem OfType.restrictTo {u : System J ι Y} (h : OfType A B m u) :
    OfType A (B.restrictTo small) m u := by
  refine ⟨fun j p hp => h.tangent j p (base_sub small j hp),?_⟩
  intro j k p hj hk
  refine (h.glue j k p (base_sub small j hj) (base_sub small k hk)).congr' ?_ EventuallyEq.rfl
  filter_upwards with q
  rw [defect,defect,shrink_transition small N hj hk]
  rfl

omit [Nonempty ι] in
theorem Formal.restrictTo {F : Coefficients U ι} (h : Formal A B F) :
    Formal A (B.restrictTo small) (JetEquations.restrict (base_sub small) F) := by
  have e (j : J) (p : Y) (hj : p ∈ V j) :
      blocks (JetEquations.restrict (base_sub small) F) j p = blocks F j p :=
    funext fun d => restrict_value (base_sub small) F d j p hj
  constructor
  · intro j p hp d a
    apply (h.hol j p (base_sub small j hp) d a).congr
    exact ((V j).isOpen.eventually_mem hp).mono fun y hy => congrFun (congrFun (e j y hy).symm d) a
  · intro m
    obtain ⟨u,hu,hi⟩ := h.stage m
    refine ⟨u,hu.restrictTo small,fun j =>
      ⟨fun p hp => (hi j).1 p (base_sub small j hp),?_⟩⟩
    intro p hp
    unfold truncated
    rw [e j p hp]
    exact (hi j).2 p (base_sub small j hp)

/-- Each coefficient extends to the original patch. Uniqueness on the
smaller cover is among all solutions, including ones given only there. -/
theorem lemma_2_4 [CompactSpace Y] [ConnectedSpace Y]
    (cov : iSup U = ⊤) (cov' : iSup V = ⊤) (cl : Cech.Closed N)
    (L : HolBundle.Object A 1) (hz : sheafI A.object (Cech.classOf cov N cl) = Line.cl L)
    (nt : Nontorsion L) (h : Infinite A B) :
    let D := B.restrictTo small
    (∃! G, Formal A D G) ∧ ∀ G, Formal A D G →
      Compatible A D G ∧ ∀ d, Extends A G d := by
  have hh : Infinite A (B.restrictTo small) := by
    intro m
    obtain ⟨u,hu⟩ := h m
    exact ⟨u,hu.restrictTo small⟩
  have hcl := shrink_closed small cl
  have he : sheafI A.object (Cech.classOf cov' _ hcl) = Line.cl L := by
    exact (congrArg (sheafI A.object) (shrink_class small cov cov' cl)).trans hz
  obtain ⟨unique,comp⟩ := lemma_2_4_vector cov' hcl L he nt hh
  refine ⟨unique,?_⟩
  intro G hG
  refine ⟨comp G hG,?_⟩
  obtain ⟨F,hF,_⟩ := (lemma_2_4_vector cov cl L hz nt h).1
  have eq := unique.unique hG (hF.restrictTo small)
  intro d
  rw [eq]
  exact ⟨U,JetEquations.value F d,small,fun a j p hp => hF.hol j p hp d a,
    fun j p hp => (restrict_value (base_sub small) F d j p hp).symm⟩

end
end KT3.VectorJet
#print axioms KT3.VectorJet.OfType.restrictTo
#print axioms KT3.VectorJet.Formal.restrictTo
#print axioms KT3.VectorJet.lemma_2_4
