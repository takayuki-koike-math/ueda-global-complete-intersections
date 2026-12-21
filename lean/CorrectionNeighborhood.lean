import CorrectionAmbient
import CorrectionWindows
import ExteriorEquation

/-! # Simultaneous holomorphic inverses on an open neighborhood of the divisor -/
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

/-- The equation and transition identity hold at every point of the
indicated open sets, using the original ambient cocycle. -/
def Linearized (V : J → Set Y) : Prop :=
  ∃ W : J → Opens X, (∀ j, W j ≤ P.W j) ∧ (∀ j p, p ∈ V j → i.val.base p ∈ W j) ∧
    (∀ p : Y, i.val.base p ∈ iSup W) ∧
    (∀ j x, x ∈ W j → AX.Good (P.corrected f j) x ∧
      ‖P.corrected f j x‖ < r ∧ P.solvesAt f j x (P.corrected f j x) ∧
      (P.corrected f j x = 0 ↔ x ∈ Set.range i.val.base)) ∧
    ∀ j k x, x ∈ W j ⊓ W k →
      transition M j k x * P.corrected f k x = P.corrected f j x ∧
      (x ∉ Set.range i.val.base →
        (P.corrected f k x)⁻¹ = transition M j k x * (P.corrected f j x)⁻¹)

theorem linearized [Finite J] [CompactSpace X] [T2Space X] [CompactSpace Y]
    (hi : ClosedEmbedding.Presentation i) {V : J → Set Y}
    (full : ∀ p, ∃ j, p ∈ V j) (hV : ∀ j, closure (V j) ⊆ (U j : Set Y))
    {C ρ : ℝ} (hC : 0 < C) (hρ : 0 < ρ) (hr : 0 < r)
    (he : UniformEstimate f C ρ)
    (hn : P.Normalized (FlatTrace.restrict i.val.base P.trace M))
    (hf : P.FiniteSystem f (FlatTrace.restrict i.val.base P.trace M)) :
    P.Linearized M f r V := by
  let F (j k : J) (x : X) := (AX.Good (P.corrected f j) x ∧
      ‖P.corrected f j x‖ < r ∧ P.solvesAt f j x (P.corrected f j x) ∧
      (P.corrected f j x = 0 ↔ x ∈ Set.range i.val.base)) ∧
      transition M j k x * P.corrected f k x = P.corrected f j x
  have near (j k : J) (p : Y) (hj : p ∈ U j) (hk : p ∈ U k) :
      ∀ᶠ x in 𝓝 (show X from i.val.base p), F j k x := by
    filter_upwards [P.corrected_near f hC hρ he hf hj hr,
      P.corrected_transition f hC hρ he hn hf hj hk,
      FlatTrace.germ i.val.base P.trace M j k p hj hk,
      (P.W j).isOpen.eventually_mem ((P.trace j p).mpr hj)] with x a b t hx
    exact ⟨⟨a.1,a.2.1,a.2.2.1,a.2.2.2.trans (eqn_zero_iff hi (P.frame j) hx)⟩,
      (congrArg (· * P.corrected f k x) t).trans b⟩
  obtain ⟨W,hw,hv,ho⟩ := P.simultaneous hV F near
  refine ⟨W,hw,hv,?_,fun j x hx => (ho j j x ⟨hx,hx⟩).1,?_⟩
  · intro p
    obtain ⟨j,h⟩ := full p
    exact Opens.mem_iSup.mpr ⟨j,hv j p h⟩
  · intro j k x hx
    have e := (ho j k x hx).2
    have ht : transition M j k x ≠ 0 :=
      norm_ne_zero_iff.mp ((point_norm _).trans_ne one_ne_zero)
    refine ⟨e,fun _ => ?_⟩
    rw [← e,mul_inv,← mul_assoc,mul_inv_cancel₀ ht,one_mul]

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.linearized
