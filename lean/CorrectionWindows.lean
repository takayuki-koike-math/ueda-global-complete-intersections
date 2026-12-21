import CorrectionShrink
import IdealOverlapRadii

/-! # One ambient shrinking for all pairs of patches -/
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


theorem simultaneous [Finite J] [CompactSpace X] [T2Space X] [CompactSpace Y]
    {V : J → Set Y} (hV : ∀ j, closure (V j) ⊆ (U j : Set Y))
    (F : J → J → X → Prop)
    (h : ∀ j k p, p ∈ U j → p ∈ U k → ∀ᶠ x in 𝓝 (show X from i.val.base p), F j k x) :
    ∃ W : J → Opens X, (∀ j, W j ≤ P.W j) ∧ (∀ j p, p ∈ V j → i.val.base p ∈ W j) ∧
      ∀ j k x, x ∈ W j ⊓ W k → F j k x := by
  let b : Y → X := i.val.base
  have pre (j : J) : ∃ A : Set X, IsOpen A ∧ b '' closure (V j) ⊆ A ∧
      closure A ⊆ (P.W j : Set X) := by
    have hc : IsCompact (b '' closure (V j)) :=
      isClosed_closure.isCompact.image (show Continuous b from i.val.base.hom.continuous)
    apply normal_exists_closure_subset hc.isClosed (P.W j).isOpen
    rintro _ ⟨p,hp,rfl⟩
    exact (P.trace j p).mpr (hV j hp)
  choose A ho ha hs using pre
  obtain ⟨G,hG,hb,hf⟩ := Correction.shrink (S := Set.range b) A F (by
    rintro j k _ ⟨p,rfl⟩ hj hk
    exact h j k p ((P.trace j p).mp (hs j hj)) ((P.trace k p).mp (hs k hk)))
  refine ⟨fun j => ⟨A j ∩ G,(ho j).inter hG⟩,?_,?_,?_⟩
  · exact fun j _ hx => hs j (subset_closure hx.1)
  · exact fun j p hp => ⟨ha j ⟨p,subset_closure hp,rfl⟩,hb ⟨p,rfl⟩⟩
  · exact fun j k x hx => hf j k x hx.1.2 hx.1.1 hx.2.1

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.simultaneous
