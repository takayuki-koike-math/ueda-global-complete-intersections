module

public import ANNS.ChapterIII.SerreSheafFormula
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # ANNS III.2.121. Integrating Serre products away from a null set -/

@[expose] public section
noncomputable section
open CategoryTheory TopologicalSpace
open ANNS.NonnegativeCohomology
namespace ANNS.ChapterIII.ComplexGeometry.Serre
open HolBundle HolBundle.Presentation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 7400


open MeasureTheory Filter HodgeVolume Partners
open scoped Topology

namespace Excision
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} {r p q n : ℕ} {b : A.Pure n}
    {E : Object A r} (g : Fundamental.Metric b)
    (u : E.data.Form ⊤ 0 p) (w : (Dual.bundle E.data).data.Form ⊤ n q)

def volume : @Measure X (borel X) :=
  let _ := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  dV g

def density : X → ℂ :=
  Hodge.value g ((evaluation E.data).wedge w u)

def away (S : Set X) : ℂ :=
  let _ := borel X
  ∫ x in S, density (E := E) g u w x ∂volume g

def Exhausts (S : ℝ → Set X) : Prop :=
  let _ := borel X
  ∀ᵐ x ∂volume g, ∀ᶠ t in 𝓝[>] (0:ℝ), x ∈ S t

theorem limit {S : ℝ → Set X} (hS : ∀ t, IsClosed (S t)) (h : Exhausts g S) :
    Tendsto (fun t => away (E := E) g u w (S t)) (𝓝[>] (0:ℝ))
      (𝓝 (Serre.integral (E := E) g u w)) := by
  let _ := borel X
  let _ : BorelSpace X := ⟨rfl⟩
  let D := density (E := E) g u w
  have hd : Integrable D (volume g) :=
    (evaluation E.data).integrable g w u (.inl ⟨Set.univ, isCompact_univ,
      fun _ _ he => (he trivial).elim⟩)
  change Tendsto (fun t => ∫ x in S t, D x ∂volume g) _ (𝓝 (∫ x, D x ∂volume g))
  simp_rw [← integral_indicator (hS _).measurableSet]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖D x‖)
    (Eventually.of_forall fun t => (hd.indicator (hS t).measurableSet).aestronglyMeasurable)
    ?_ hd.norm ?_
  · refine Eventually.of_forall fun t => Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ S t
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      simp
  · filter_upwards [show ∀ᵐ x ∂volume g, ∀ᶠ t in 𝓝[>] (0:ℝ), x ∈ S t from h] with x hx
    exact tendsto_const_nhds.congr' (hx.mono fun _ ht => (Set.indicator_of_mem ht D).symm)

end Excision
end ANNS.ChapterIII.ComplexGeometry.Serre
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.Excision.limit
