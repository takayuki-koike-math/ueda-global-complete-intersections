import PanelLaurentCover

/-! # Regularized tests for the deformed sequence -/
namespace KT3.SerreRestriction
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ManifoldExteriorDerivative
open StructureDual CanonicalDual IdealSequence SerreTube KahlerOne
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes


open KT3.Normal MovingChart

namespace NormalCover
variable {hi gx} (F : NormalCover hi gx by')

open Set ANNS.FiberRotation
variable (gy : Fundamental.Metric by')


open MeasureTheory
namespace Panels
variable {F gy} (P : Panels F gy)
open KT3.SerreTube.Face ANNS.ChapterIII
variable {s : ℝ}


open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite


open LaurentFamily.Transverse
variable [SecondCountableTopology X] [T2Space Y]

variable {t : ℝ} (ht : 0 < t) (hr : t < P.radius)
    (b : ℕ → Space gy) (f : ℕ → PoleForm hi bx by') (a : PoleForm hi bx by')

/-- Only a tail of the sequence has to satisfy the deformed equation. -/
structure Sequence where
  S : Set ℕ
  large : S ∈ (atTop : Filter ℕ)
  chart : ∀ n ∈ S, P.Input ht hr (b n) (f n)

namespace Sequence
variable {P ht hr b f}
    (D : P.Sequence ht hr b f)

def primitive (n : ℕ) : PoleChart.TestForm bx (2*(q+1)) :=
  if h : n ∈ D.S then (D.chart n h).tests.choose else 0

def B (n : ℕ) : PoleChart.TestForm bx (2*(q+1)+1) :=
  if h : n ∈ D.S then (D.chart n h).tests.choose_spec.choose else 0

theorem formulas {n : ℕ} (h : n ∈ D.S) :
    (D.chart n h).atlas.Reads (D.primitive n) (D.B n) := by
  rw [primitive,B,dite_eq_left h,dite_eq_left h]
  exact (D.chart n h).tests.choose_spec.choose_spec

variable [MeasurableSpace Y] [BorelSpace Y]
def tube (D : P.Sequence ht hr b f) : ParallelTube (Space gy) b := by
  let := bx.charted
  let := bx.real ∞
  exact {
    F := P.innerTube ht hr
    a := D.primitive
    s := D.B
    ξ := PoleChart.extension hi gx a ht
    α := Projected.connection hi gx gy
    smooth := Projected.connection_smooth hi gx gy
    patches := by
      filter_upwards [D.large] with n hn
      exact (D.formulas hn).1 }

end Sequence

variable [MeasurableSpace Y] [BorelSpace Y]
variable {E : Type} [TopologicalSpace E] (u : ℕ → E) (σ : E)
    {V : Submodule ℂ (Space gy)} {η : ℕ → Space gy} (L : OrthogonalLimit V η)

def Estimated (D : P.Sequence ht hr (L.b ∘ L.φ) f) : Prop :=
  let R := (D.tube a).toRegularized.toChart.toFixed
  Nonempty (CoefficientModel E u σ (Space gy) R.boundary R.bulk R.value)

/-- The estimates are required only for the actual tests constructed from
the Laurent patches and the pullback of the mixed one-form. -/
theorem stepTwo_of_sequence
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ht : 0 < t, ∀ hr : t < P.radius,
      ∃ D : P.Sequence ht hr (L.b ∘ L.φ) f, P.Estimated ht hr f a u σ L D) :
    P.StepTwo u σ L a (holomorphic gy L.v) := by
  let := bx.charted
  let := bx.real ∞
  refine ⟨Projected.mixedTest hi gx gy L.v,P.projected_mixed L.v,?_⟩
  filter_upwards [h] with t h'
  intro ht hr
  obtain ⟨D,hD⟩ := h' ht hr
  exact ⟨D.tube a,rfl,Projected.mixedTest_eq hi gx gy L.v,hD⟩

end Panels
end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.NormalCover.Panels.Sequence.formulas
#print axioms KT3.SerreRestriction.NormalCover.Panels.Sequence.tube
#print axioms KT3.SerreRestriction.NormalCover.Panels.stepTwo_of_sequence
