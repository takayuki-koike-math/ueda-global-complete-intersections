import PanelOneForm

/-! # Simultaneous metric boundary readings for the two sides of the divisor -/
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
set_option maxHeartbeats 1050000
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

open ANNS.ChapterIII
variable [SecondCountableTopology X] [T2Space Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]

/-- One oriented cover, one measurable partition and a common positive
radius work for every pole and both tests. The integrals here are over
the selected parametrizations. Intrinsic Stokes integrals enter later. -/
theorem boundary_limits (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx) (gy : Fundamental.Metric by') :
    ∃ (G : NormalCover hi gx by') (P : Panels G gy),
      G.LinearFrames ∧ G.Rotations ∧ 0 < P.radius ∧
      (∀ s : ℝ, 0 < s → s < P.radius →
        BijOn (P.param s) (univ ×ˢ Ico (0:ℝ) (2*Real.pi))
          {x | SerreRestriction.radius hi gx by' x = s}) ∧
      ∀ (a : PoleForm hi bx by') (u : HolOne bx) (α : Panels.Test bx),
        let μ := HodgeVolume.dV gy
        let ν := LocalDisk.periodMeasure μ
        (∀ s : ℝ, 0 < s → s < P.radius →
          Integrable (P.outerDensity a u s) ν ∧ Integrable (P.innerDensity a (P.coeff α) s) ν) ∧
        Tendsto (fun s => ∫ p, P.outerDensity a u s p ∂ν) (𝓝[>] (0:ℝ))
          (𝓝 (-(2 * (Real.pi : ℂ) * Complex.I) * ∫ y, P.outerResidue a u y ∂μ)) ∧
        Tendsto (fun s => ∫ p, P.innerDensity a (P.coeff α) s p ∂ν) (𝓝[>] (0:ℝ))
          (𝓝 (-(2 * (Real.pi : ℂ) * Complex.I) *
            ∫ y, P.innerResidue a (P.coeff α) (P.coeff_continuous α) y ∂μ)) := by
  let G := linearCover hi gx by'
  let P := G.panels gy
  refine ⟨G,P,linearCover_linear hi gx by',linearCover_rotations hi gx by',P.pos,
    fun _ => P.param_bij,?_⟩
  intro a u α μ ν
  exact ⟨fun _ hs hr => ⟨(P.outer_integral μ a u hs hr).1,
    (P.inner_integral μ a (P.coeff α) (P.coeff_continuous α) hs hr).1⟩,
    P.metric_outer a u,P.metric_inner α a⟩

end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.NormalCover.boundary_limits
