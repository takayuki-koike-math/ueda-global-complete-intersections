import FlatFrameClass

/-! # §2.2. Lemma 2.2. Smooth unit frames near the trivial line -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open AnalyticGeometry AnalyticGeometry.Picard AnalyticGeometry.Picard.Torus
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext Cech.realModule complexOnO realOnO towerOnO realBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8500
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI
open Deformation
noncomputable section

open KT3.KahlerOne KT3.LaurentFamily
variable {X : TopCat.{0}} [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    {A : Atlas X} {n q : ℕ}

attribute [local instance] picTopology
variable [MeasurableSpace X] [BorelSpace X] {b : A.Pure n}
    (g : Fundamental.Metric b) (hk : g.Kahler)

include hk in
/-- The two neighborhoods depend on the metric. For every line in the Picard
neighborhood one obtains both formulas in the same unit frame. Uniqueness
tests arbitrary smooth unit coefficients satisfying the connection equation.
The chosen parameters are holomorphic one-forms via KahlerOne.holomorphic. -/
theorem lemma_2_2 :
    ∃ B ∈ 𝓝 (0 : Space g), ∃ W ∈ 𝓝 (0 : Pic A), ∃ η : Pic A → Space g,
      η 0 = 0 ∧ ContinuousAt η 0 ∧
      (∀ E ∈ W, η E ∈ B ∧
        (∃ L : HolBundle.Object A 1, Line.cl L = E.val) ∧
        ∀ L : HolBundle.Object A 1, Line.cl L = E.val →
          Formulas g L (η E) ∧ (∃! a, a ∈ B ∧ FrameEquation g L a) ∧
          (∀ a ∈ B, FrameEquation g L a ↔ a = η E)) ∧
      (∀ E : ℕ → Pic A, Tendsto E atTop (𝓝 0) →
        (∀ᶠ k in atTop, E k ∈ W) ∧
        ∀ a : ℕ → Space g, (∀ᶠ k in atTop, a k ∈ B ∧
          ∃ L : HolBundle.Object A 1, Line.cl L = (E k).val ∧ FrameEquation g L (a k)) →
          Tendsto (fun k => ‖a k‖) atTop (𝓝 0) ∧
          ∀ᶠ k in atTop, E k ≠ 0 ↔ a k ≠ 0) := by
  obtain ⟨B,hB,W,hW,η,hη,hc,hs,hi,ht⟩ := small_parameters g hk
  refine ⟨B,hB,W,hW,η,hη,hc,?_,?_⟩
  · intro E hE
    obtain ⟨hm,he⟩ := hs E hE
    obtain ⟨L,hL,_⟩ := representative g hk (η E)
    refine ⟨hm,⟨L,hL.trans (congrArg Subtype.val he)⟩,?_⟩
    intro M hM
    have hclass := (congrArg Subtype.val he).trans hM.symm
    have spec (a : Space g) (ha : a ∈ B) : FrameEquation g M a ↔ a = η E := by
      rw [(frame_class g hk M a).1,hM]
      constructor
      · intro heq
        exact (hi a ha).symm.trans (congrArg η (Subtype.ext heq))
      · rintro rfl
        exact congrArg Subtype.val he
    exact ⟨(frame_class g hk M (η E)).2.mpr hclass,
      ⟨η E,⟨hm,(spec (η E) hm).mpr rfl⟩,fun a ha => (spec a ha.1).mp ha.2⟩,spec⟩
  · intro E hE
    refine ⟨hE.eventually hW,?_⟩
    intro a ha
    apply ht E hE a
    filter_upwards [ha] with k hk'
    obtain ⟨hb,L,hL,hf⟩ := hk'
    exact ⟨hb,Subtype.ext (((frame_class g hk L (a k)).1.mp hf).trans hL)⟩

end
end KT3.CI
#print axioms KT3.CI.lemma_2_2
