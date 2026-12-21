import ProductDisc

/-! # The single Laurent family containing every twist and every pole order -/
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

variable {P}

/-- Only the geometric changes near the compact mixed sets are fixed.
These identities compare the transverse discs, independently of the section. -/
structure Compatible (P : ProductCover i O n) (V : J → Set Y) where
  changes : Leading.CompactChanges A O V
  base : ∀ j k p, p ∈ O j → p ∈ O k →
    changes.base j k p =ᶠ[𝓝 0] P.projectBase k ∘ P.ray j p
  factor : ∀ j k p, p ∈ O j → p ∈ O k →
    changes.L j k p =ᶠ[𝓝 0] P.factor j k ∘ P.ray j p

namespace Compatible
variable (B : P.Compatible V) (full : ∀ p, ∃ j, p ∈ V j) (cov : iSup O = ⊤)
    (cl : Cech.Closed N) (hN : P.Normalized N)

include hN in
theorem aligned (D : P.Datum cov) :
    B.changes.Aligned D.edge N D.ν D.coeff := by
  intro j k p hj hk
  have ht := B.changes.inner k (subset_closure hk)
  exact ⟨D.geom hN hj ht,(B.base j k p hj ht).symm,(B.factor j k p hj ht).symm⟩

variable [CompactSpace Y] [T2Space Y] [Finite J]
def family (hN : P.Normalized N) (cl : Cech.Closed N) (full : ∀ p, ∃ j, p ∈ V j) :
    LaurentFamily A O (P.Datum cov) :=
  LaurentFamily.ofCompactChanges B.changes full cov N cl
    Datum.edge Datum.closed Datum.nontrivial Datum.ν Datum.coeff
    (fun D l _ => P.holCoef D.ν D.v D.hol l)
    (fun D _ _ _ hj hk => ⟨D.geom hN hj hk⟩)
    (fun D => B.aligned cov hN D)

def sections : P.Sections (B.family cov hN cl full) where
  s := Datum.s
  v := Datum.v
  hol := Datum.hol
  pole := Datum.pole
  coefficient _ _ _ _ _ _ := rfl
  overlap := Datum.overlap

theorem bound (hu : (B.family cov hN cl full).Uniform) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ P.Bound cov C ρ := by
  obtain ⟨C,ρ,hc,hr,_,h⟩ := hu
  exact ⟨C,ρ,hc,hr,h⟩

end Compatible
end ProductCover
end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.Compatible.aligned
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.Compatible.family
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.Compatible.sections
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.Compatible.bound
