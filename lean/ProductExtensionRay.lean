import ProductSections
import ProductCharts
import CompactDiscs

/-! # The genuine normal line in a fixed product chart -/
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

def ray (j : J) (p : Y) (w : ℂ) : X :=
  (P.c j).symm ((scalarBlocks n).symm (P.d j p,w))

theorem center_coords {j : J} {p : Y} (hp : p ∈ O j) :
    (scalarBlocks n).symm (P.d j p,0) = P.c j (i.val.base p) := by
  apply (scalarBlocks n).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact Prod.ext (P.first j p hp).symm (P.on_axis hp).symm

theorem ray_zero {j : J} {p : Y} (hp : p ∈ O j) :
    P.ray j p 0 = i.val.base p := by
  rw [ray,P.center_coords hp,(P.c j).left_inv (P.inside hp)]

theorem ray_cont {j : J} {p : Y} (hp : p ∈ O j) :
    ContinuousAt (P.ray j p) 0 := by
  have h : (scalarBlocks n).symm (P.d j p,0) ∈ (P.c j).target := by
    rw [P.center_coords hp]
    exact (P.c j).map_source (P.inside hp)
  have ht : Continuous (fun w : ℂ => (scalarBlocks n).symm (P.d j p,w)) :=
    (scalarBlocks n).symm.continuous.comp (continuous_const.prodMk continuous_id)
  exact ((P.c j).symm.continuousAt h).comp (f := fun w : ℂ =>
    (scalarBlocks n).symm (P.d j p,w)) ht.continuousAt

theorem ray_coords {j : J} {p : Y} (hp : p ∈ O j) :
    ∀ᶠ w in 𝓝 (0 : ℂ), scalarBlocks n (P.c j (P.ray j p w)) = (P.d j p,w) := by
  have h : (scalarBlocks n).symm (P.d j p,0) ∈ (P.c j).target := by
    rw [P.center_coords hp]
    exact (P.c j).map_source (P.inside hp)
  have ht : Continuous (fun w : ℂ => (scalarBlocks n).symm (P.d j p,w)) :=
    (scalarBlocks n).symm.continuous.comp (continuous_const.prodMk continuous_id)
  filter_upwards [ht.continuousAt.eventually ((P.c j).open_target.eventually_mem h)] with w hw
  rw [ray,(P.c j).right_inv hw,ContinuousLinearEquiv.apply_symm_apply]

end ProductCover
end StepTwo
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.StepTwo.ProductCover.ray_zero
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.ray_cont
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.ray_coords
