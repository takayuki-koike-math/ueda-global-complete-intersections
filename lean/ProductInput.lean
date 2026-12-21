import ProductCharts
import ProductSections
import CompactDiscs

/-! # The input of Proposition 4.1 quantified over all pole orders and twists -/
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

    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)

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
variable {J Q : Type} {O : J → Opens Y} {F : LaurentFamily A O Q}

namespace StepTwo

open AnalyticGeometry.Adjunction
open Descent.Frame
variable {V W : Opens X} {x : X}

open Asymptotics

open KT3.Primitive
variable {n : ℕ} {N : Edges O Torus}

namespace ProductCover
variable (P : ProductCover i O n)
open DivisorSystem

variable {cov : iSup O = ⊤} {V : J → Set Y}

/-- One nontrivial unitary flat cocycle, a positive pole cap, and local
meromorphic coefficients. Only the full meromorphic expressions enter
the order-one overlap condition. -/
structure Datum (cov : iSup O = ⊤) where
  edge : Edges O Torus
  closed : Cech.Closed edge
  nontrivial : Cech.classOf cov edge closed ≠ 0
  ν : ℕ
  pos : 0 < ν
  s : J → X → ℂ
  v : J → X → ℂ
  hol : ∀ j x, x ∈ P.W j → AX.Good (v j) x
  pole : ∀ j x, x ∈ P.W j → Atlas.extend (eqn (P.frame j)) x ≠ 0 →
    v j x = Atlas.extend (eqn (P.frame j)) x ^ ν * s j x
  overlap : ∀ j k p, p ∈ O j → p ∈ O k →
    (fun x => transition edge j k p * s k x - s j x)
      =O[𝓝[{x | Atlas.extend (eqn (P.frame j)) x ≠ 0}] (show X from i.val.base p)]
        Atlas.extend (eqn (P.frame j))

variable {P}
namespace Datum
variable (D : P.Datum cov)

def coeff (l : ℕ) (j : J) := chartCoeff D.ν (P.c j) (P.d j) (D.v j) l

theorem computed {j : J} {p : Y} (hp : p ∈ O j) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧
      ∀ w : ℂ, w ≠ 0 →
        chartNumerator (P.c j) (D.v j) (P.d j p,w) * w⁻¹ ^ D.ν =
          value D.ν D.coeff j p w + w * R w := by
  let f := chartNumerator (P.c j) (D.v j)
  have hz : scalarBlocks n (P.c j (i.val.base p)) = (P.d j p,0) :=
    Prod.ext (P.first j p hp) (P.on_axis hp)
  have ha : AnalyticAt ℂ f (P.d j p, (0 : ℂ)) := by
    rw [← hz]
    exact chartNumerator_hol (P.c j) (D.v j) (P.ambient j) (P.inside hp)
      (D.hol _ _ ((P.trace j p).mpr hp))
  refine ⟨fun w => (LaurentDivide.shift^[D.ν+1] f) (P.d j p,w),?_,?_⟩
  · exact (LaurentDivide.analytic_iterate ha _).comp (analyticAt_const.prod analyticAt_id)
  · intro w hw
    exact LaurentDivide.expansion D.ν f (P.d j p) hw

end Datum

/-- The same constants apply to every member of the entire input type. -/
def Bound (P : ProductCover i O n) (cov : iSup O = ⊤) (C ρ : ℝ) : Prop :=
  ∀ (D : P.Datum cov) (M : ℝ), 0 ≤ M → CircleBound O D.ν D.coeff ρ M →
    ∀ j p, p ∈ O j → ‖D.coeff 0 j p‖ ≤ C * M

end ProductCover
end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.Datum.computed
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.Bound
