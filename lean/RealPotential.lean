import MixedPrimitive
import PotentialTurns

/-! # The coordinate differential of a local system of real potentials -/

namespace KT3.LaurentFamily.Potential
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ManifoldExteriorDerivative ANNS.ChartScalarReconstruction
open StructureDual SerreTube
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

open Step2Flat Set
open scoped ComplexConjugate

open KahlerOne
variable {Y : TopCat.{0}} [T2Space Y] [CompactSpace Y] {A : Atlas Y} {q : ℕ}
    {b : A.Pure (q+1)} (g : Fundamental.Metric b) (η : Space g)
    {J : Type} {O : J → Opens Y}

def Differential (D : Potential O) : Prop :=
  letI := b.charted
  ∀ j t y, y ∈ O j → y ∈ (b.coord t).source →
    ContDiffAt ℝ ∞ (D.p j ∘ (b.coord t).symm) (b.coord t y) ∧
    dc (fun z => HodgeGauge.factor * (D.p j ((b.coord t).symm z) : ℂ)) (b.coord t y) =
      coordinate (b.coord t) (mixedSpace g η) (b.coord t y)

end
end KT3.LaurentFamily.Potential
#print axioms KT3.LaurentFamily.Potential.Differential
