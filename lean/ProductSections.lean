import ProductCover
import LaurentDivideChart
import DivisorGerm

/-! # From holomorphic numerators on the product charts to Step 2 -/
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

/-- A collection of meromorphic sections expressed in the initial coordinates.
The numerator is holomorphic even on the divisor. The overlap condition
refers to the original sections, before discarding any positive powers. -/
structure Sections (F : LaurentFamily A O Q) where
  s : Q → J → X → ℂ
  v : Q → J → X → ℂ
  hol : ∀ u j x, x ∈ P.W j → AX.Good (v u j) x
  pole : ∀ u j x, x ∈ P.W j → (P.system F).w j x ≠ 0 →
    v u j x = (P.system F).w j x ^ F.cap u * s u j x
  coefficient : ∀ u j l, l ≤ F.cap u → ∀ y ∈ O j,
    F.coeff u l j y = chartCoeff (F.cap u) (P.c j) (P.d j) (v u j) l y
  overlap : ∀ (u : Q) (j k : J) (p : Y), p ∈ O j → p ∈ O k →
    (fun x => transition (F.edge u) j k p * s u k x - s u j x)
      =O[𝓝[{x | (P.system F).w j x ≠ 0}] (show X from i.val.base p)] (P.system F).w j

variable {P}

def Sections.meromorphic (S : P.Sections F) : (P.system F).Meromorphic F where
  sectionValue := S.s
  overlap := fun u j k p hj hk => S.overlap u j k p ((P.trace j p).mp hj) ((P.trace k p).mp hk)
  numerator := by
    intro u j p hj
    have hm : (P.system F).base j (i.val.base p) ∈ O j := (P.project hj).1
    refine ⟨Numerator.ofSection hj (P.c j) (P.d j) (S.v u j)
      (P.ambient j) (fun _ hx => P.src j hx) (P.sub j hm) (P.last j)
      (fun _ hx => (P.project hx).2) (S.hol u j _ hj) (S.pole u j) ?_⟩
    intro l hl
    filter_upwards [(O j).isOpen.mem_nhds hm] with y hy
    exact S.coefficient u j l hl y hy

def Sections.equations [CompactSpace X] {P : ProductCover i O (q+1)} (S : P.Sections F)
    (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1)) :
    Equations bx by' i F :=
  (P.system F).equations bx by' hi S.meromorphic.orderOne

end ProductCover
end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.Sections.meromorphic
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.Sections.equations
