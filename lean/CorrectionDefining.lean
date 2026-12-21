import CorrectionUnit

/-! # Defining functions and their units on the same neighborhood -/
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


variable (M : Edges P.W Torus) (f : Site U → ℕ → ℂ) (r : ℝ)

/-- On one open cover near the divisor the sums define holomorphic
coordinates. Each change of generator is a unit, equal to one on the
divisor, and the transition identity is exact on the entire overlap. -/
def DefiningSystem (V : J → Set Y) : Prop :=
  ∃ W : J → Opens X, (∀ j, W j ≤ P.W j) ∧ (∀ j p, p ∈ V j → i.val.base p ∈ W j) ∧
    (∀ p : Y, i.val.base p ∈ iSup W) ∧
    (∀ j x, x ∈ W j → AX.Good (P.corrected f j) x ∧
      ‖P.corrected f j x‖ < r ∧ P.solvesAt f j x (P.corrected f j x) ∧
      (P.corrected f j x = 0 ↔ x ∈ Set.range i.val.base) ∧
      AX.Good (P.generatorUnit f j) x ∧ P.generatorUnit f j x ≠ 0 ∧
      P.w j x = P.generatorUnit f j x * P.corrected f j x ∧
      (x ∈ Set.range i.val.base → P.generatorUnit f j x = 1)) ∧
    ∀ j k x, x ∈ W j ⊓ W k →
      transition M j k x * P.corrected f k x = P.corrected f j x ∧
      (x ∉ Set.range i.val.base →
        (P.corrected f k x)⁻¹ = transition M j k x * (P.corrected f j x)⁻¹)

theorem defining_system [Finite J] [CompactSpace X] [T2Space X] [CompactSpace Y]
    (hi : ClosedEmbedding.Presentation i) {V : J → Set Y}
    (full : ∀ p, ∃ j, p ∈ V j) (hV : ∀ j, closure (V j) ⊆ (U j : Set Y))
    {C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ) (hr : 0 < r)
    (he : UniformEstimate f C ρ)
    (hn : P.Normalized (FlatTrace.restrict i.val.base P.trace M))
    (hf : P.FiniteSystem f (FlatTrace.restrict i.val.base P.trace M)) :
    P.DefiningSystem M f r V := by
  obtain ⟨W,hw,hv,hu,hd,ht⟩ := P.linearized M f r hi full hV hC hρ hr he hn hf
  refine ⟨W,hw,hv,hu,?_,ht⟩
  intro j x hx
  obtain ⟨ha,hb,hc,hz⟩ := hd j x hx
  exact ⟨ha,hb,hc,hz,P.generator_on f hC hρ he hf (hw j hx) ha hz
    (eqn_zero_iff hi (P.frame j) (hw j hx))⟩

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.defining_system
