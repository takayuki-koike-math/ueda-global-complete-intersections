import ProjectionBand
import TransverseGerm
import ProjectedFamily

/-! # Holomorphic input at a point of the divisor

This data has no metric radius, parallel frames, sequences, partitions
or hypotheses about the intersections of integration charts. -/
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
set_option maxHeartbeats 1250000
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

open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII.OrderedCech ANNS.ChapterIII.FiberExpansion
open NormalCover
open Leading Laurent Set
open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
variable [T2Space Y] {J Q : Type} {O : J → Opens Y} {F : LaurentFamily A O Q}

namespace StepTwo

variable {hi gx} (bx by' i F)
structure Germ (p : Y) (a : Finset J) (π₀ : J → X → Y) (w₀ : J → X → ℂ) where
  j₀ : chartIndex bx
  R : ResidueStalks.Patch i bx by'
  mem : i.val.base p ∈ domain R j₀
  k : J
  active : k ∈ a
  U : Set (H (q+1+1))
  nbhd : U ∈ 𝓝 (PoleChart.chosen bx j₀ (i.val.base p))
  base : J → PolydiscSpace (q+1+1) → Y
  baseHol : ∀ j ∈ a, ∀ y ∈ U, HolBase A (base j) (PoleChart.φ R j₀ y)
  w : J → PolydiscSpace (q+1+1) → ℂ
  eqn : ∀ j, ∀ y ∈ U, AnalyticAt ℂ (w j) (PoleChart.φ R j₀ y)
  ratio : J → PolydiscSpace (q+1+1) → ℂ
  ratioHol : ∀ j, ∀ y ∈ U, AnalyticAt ℂ (ratio j) (PoleChart.φ R j₀ y)
  ratioEq : ∀ j, ∀ y ∈ U, w j (PoleChart.φ R j₀ y) = ratio j (PoleChart.φ R j₀ y) * w k (PoleChart.φ R j₀ y)
  quotient : Q → J → PolydiscSpace (q+1+1) → ℂ
  quotientHol : ∀ q j, j ∈ a → ∀ y ∈ U, AnalyticAt ℂ (quotient q j) (PoleChart.φ R j₀ y)
  glue : ∀ q j, j ∈ a → ∀ y ∈ U,
    (PoleChart.chosen bx j₀).symm y ∉ range (i.val.base : Y → X) →
    transition (F.edge q) j k p *
        value (F.cap q) (F.coeff q) k (base k (PoleChart.φ R j₀ y)) (w k (PoleChart.φ R j₀ y)) -
      value (F.cap q) (F.coeff q) j (base j (PoleChart.φ R j₀ y)) (w j (PoleChart.φ R j₀ y)) =
      w j (PoleChart.φ R j₀ y) * quotient q j (PoleChart.φ R j₀ y)
  read_base : ∀ l ∈ a, ∀ z ∈ U, π₀ l ((PoleChart.chosen bx j₀).symm z) = base l (PoleChart.φ R j₀ z)
  read_w : ∀ l ∈ a, ∀ z ∈ U, w₀ l ((PoleChart.chosen bx j₀).symm z) = w l (PoleChart.φ R j₀ z)
  denom : ∀ z ∈ U, w k (PoleChart.φ R j₀ z) = PoleChart.denom R j₀ z
  transverse : ∀ l ∈ a, ∃ c : OpenPartialHomeomorph (H (q+1+1)) (PolydiscSpace (q+1) × ℂ),
    PoleChart.chosen bx j₀ (i.val.base p) ∈ c.source ∧
    AnalyticOnNhd ℂ (PoleChart.φ R j₀ ∘ c.symm) c.target ∧
    ∀ z ∈ c.source, w l (PoleChart.φ R j₀ z) = (c z).2

structure Equations where
  W : J → Set X
  base : J → X → Y
  w : J → X → ℂ
  op : ∀ l, IsOpen (W l)
  cover : range (i.val.base : Y → X) ⊆ ⋃ l, W l
  trace : ∀ l y, i.val.base y ∈ W l → y ∈ O l
  maps : ∀ l x, x ∈ W l → base l x ∈ O l
  zero : ∀ l x, x ∈ W l → (w l x = 0 ↔ x ∈ range (i.val.base : Y → X))
  germs : ∀ p : Y, ∀ a : Finset J, a.Nonempty → (∀ l ∈ a, i.val.base p ∈ W l) →
    Nonempty (Germ bx by' i F p a base w)

variable {bx by' i F} [Fintype J] [SecondCountableTopology X]
namespace Equations
variable (E : Equations bx by' i F)

def partition : Weights i bx E.W := weights hi bx E.op E.cover

def active (p : Y) : Finset J := by
  let := bx.charted
  exact (E.partition (hi := hi)).active (i.val.base p)

omit [CompactSpace Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology X] in
theorem active_mem (p : Y) {l : J} (hl : l ∈ E.active (hi := hi) p) :
    i.val.base p ∈ E.W l := by
  let := bx.charted
  let P := E.partition (hi := hi)
  exact P.sub l (P.mem_active.mp hl)

def chart (hi : ClosedEmbedding.Presentation i) (p : Y) :
    Germ bx by' i F p (E.active (hi := hi) p) E.base E.w := by
  let := bx.charted
  let P := E.partition (hi := hi)
  exact Classical.choice (E.germs p _ (P.active_nonempty (P.sub_region ⟨p,rfl⟩))
    (fun _ hl => E.active_mem p hl))
end Equations

end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.Equations.partition
#print axioms KT3.SerreRestriction.StepTwo.Equations.chart
