import JetCompatibility
import JetShrink

/-! # Lemma 2.4 on a smaller fixed cover with extensions past its closures -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
open KT3.IdealSequence
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
open ANNS.ChapterIII.ComplexTangent KT3.Laurent KT3.Leading
open ANNS.ChapterIII.FiberExpansion
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n)
    {N : Edges U Torus} (hn : P.Normalized N)
    {j k : J} {p : Y} (hj : p ∈ U j) (hk : p ∈ U k)

variable {d m : ℕ} {u v : J → X → ℂ} {f g : Site U → ℕ → ℂ}
open KT3.Jet (Order)


theorem lemma_2_4_extended [CompactSpace Y] [ConnectedSpace Y] {cov : iSup U = ⊤}
    {cl : Cech.Closed N} (hn : P.Normalized N) (nt : NoTorsion cov N cl)
    (h : P.InfiniteIdealType N) {V : J → Opens Y}
    (small : ∀ j, closure (V j : Set Y) ⊆ (U j : Set Y)) (cov' : iSup V = ⊤) :
    let Q := P.shrinkBase small
    let M := shrinkEdges small N
    (∃! g, Q.FormalCorrection M g) ∧
      ∀ g, Q.FormalCorrection M g → ExtendsCoefficients A g ∧ Q.CompatibleJets M g := by
  let Q := P.shrinkBase small
  let M := shrinkEdges small N
  have ht := (P.infinite_type_iff_ideal N).mpr h
  obtain ⟨f,hf,_⟩ := P.formal_correction hn nt ht
  obtain ⟨hn',nt',hf',he⟩ := P.shrink_system small f hn hf.finite nt cov'
  have hi : Q.InfiniteType M := Q.infinite_of_finite hf'
  refine ⟨Q.formal_correction hn' nt' hi,?_⟩
  intro g hg
  have eq : g = shrinkFamily small f := by
    funext s l
    cases l with
    | zero => exact (hg.slot s).trans (hf.slot _).symm
    | succ l => exact Q.finite_unique hn' nt' hi hg.finite hf' s _ (Nat.succ_pos _)
  exact ⟨eq.symm ▸ he,Q.compatible_jets hg⟩

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.lemma_2_4_extended
