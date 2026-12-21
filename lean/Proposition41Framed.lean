import UniformSupremum
import FramedSections

/-! # Proposition 4.1 for the fixed covering and parallel local frames

For every allowed radius cap, the same constants work for all twists,
pole orders and local sections. The supremum formulation allows infinity.
The real-valued statement only requires finiteness on the right. -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000

open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual HolBundle
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
open AnalyticGeometry.Picard.Torus (realEquiv)

namespace KT3.LaurentFamily
noncomputable section

open KahlerOne
variable {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  [ConnectedSpace Y]
  {J Q : Type} {U : J → Opens Y} {A : Atlas Y} {AX : Atlas X}
  {q : ℕ} {bx : AX.Pure (q+1+1)} (by' : A.Pure (q+1)) {i : A.object ⟶ AX.object}

variable (hi : ClosedEmbedding.Presentation i)
  (gx : Fundamental.Metric bx) (hx : gx.Kahler)

open SerreRestriction NormalCover Laurent Leading
open Transverse
set_option synthInstance.maxSize 65536

variable [Fintype J]

open StepTwo

open scoped ENNReal

namespace Supremum

def Estimate (C : ℝ) (a b : ℝ≥0∞) : Prop :=
  a ≤ ENNReal.ofReal C * b ∧
    (b ≠ ⊤ → a ≠ ⊤ ∧ a.toReal ≤ C * b.toReal)

theorem estimate {C : ℝ} (hc : 0 < C) {a b : ℝ≥0∞}
    (h : a ≤ ENNReal.ofReal C * b) : Estimate C a b := by
  refine ⟨h,fun hb => ?_⟩
  have ht : ENNReal.ofReal C * b ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb
  refine ⟨ne_top_of_le_ne_top ht h,?_⟩
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le] using ENNReal.toReal_mono ht h

end Supremum

include hi hx by' in
theorem proposition_4_1
    (P : ProductCover i U (q+1))
    (hc : ∀ j, Convex ℝ (P.d j '' (U j : Set Y)))
    (hne : ∀ j, (U j : Set Y).Nonempty)
    {V : J → Set Y} (full : ∀ p, ∃ j, p ∈ V j) (E : P.Extension V)
    (cov : iSup U = ⊤) (N : Edges U Torus) (cl : Cech.Closed N) (hn : P.Normalized N)
    (noExt : ∀ m : ℕ, 0 < m → ∀ u, pullUnit i u ≠ m • Cech.classOf cov N cl)
    {ρ₀ : ℝ} (h₀ : 0 < ρ₀) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ ρ₀ ∧ ∀ F : P.Framed cov,
      Supremum.Estimate C F.datum.constantNorm (F.datum.principalNorm ρ) := by
  obtain ⟨C,ρ,hC,hρ,hle,h⟩ :=
    uniform_supremum by' hi gx hx P hc hne full E cov N cl hn noExt h₀
  exact ⟨C,ρ,hC,hρ,hle,fun F => Supremum.estimate hC (h F.datum)⟩

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.Supremum.estimate
#print axioms KT3.LaurentFamily.proposition_4_1
