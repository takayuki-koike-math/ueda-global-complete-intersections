import PanelSphere

/-! # Inner boundary data from an ambient smooth one-form -/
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
namespace Panels
variable {F gy} (P : Panels F gy)
open KT3.SerreTube.Face ANNS.ChapterIII
variable {s : ℝ}


open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

abbrev Test (bx : AX.Pure (q+1+1)) :=
  letI := bx.charted
  letI := bx.real ∞
  SmoothForms (m := 1) (centers bx)

variable (α : Test bx)

def coeff (l : Fin P.C.count) (p : (P.panel l).K × ℂ) : Form (H (q+1+1)) 1 := by
  let := bx.charted
  let := bx.real ∞
  let c := (centers bx).chart (P.panel l).j
  exact coordinate c (scalarForm (centers bx) α) (c ((P.panel l).D.f p))

theorem coeff_continuous (l : Fin P.C.count) :
    ContinuousOn (P.coeff α l) (KT3.Normal.cylinder (P.panel l).K (P.panel l).r) := by
  let := bx.charted
  let := bx.real ∞
  let c := (centers bx).chart (P.panel l).j
  let D := (P.panel l).D
  have h : MapsTo D.f (KT3.Normal.cylinder (P.panel l).K (P.panel l).r) c.source :=
    fun _ hp => (D.hm hp).1
  exact (ANNS.ManifoldExteriorDerivative.coordinate_smooth (centers bx) α
    (P.panel l).j).continuousOn.comp (c.continuousOn.comp D.hf h)
      (fun _ hp => c.map_source (h hp))

variable [SecondCountableTopology X] [T2Space Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y] (a : PoleForm hi bx by') (u : HolOne bx)

theorem metric_inner :
    Tendsto (fun s => ∫ p, P.innerDensity a (P.coeff α) s p
      ∂LocalDisk.periodMeasure (HodgeVolume.dV gy)) (𝓝[>] (0:ℝ))
      (𝓝 (-(2 * (Real.pi : ℂ) * Complex.I) *
        ∫ y, P.innerResidue a (P.coeff α) (P.coeff_continuous α) y ∂HodgeVolume.dV gy)) :=
  P.inner_glued (HodgeVolume.dV gy) a (P.coeff α) (P.coeff_continuous α)

theorem metric_outer :
    Tendsto (fun s => ∫ p, P.outerDensity a u s p
      ∂LocalDisk.periodMeasure (HodgeVolume.dV gy)) (𝓝[>] (0:ℝ))
      (𝓝 (-(2 * (Real.pi : ℂ) * Complex.I) * ∫ y, P.outerResidue a u y ∂HodgeVolume.dV gy)) :=
  P.outer_glued (HodgeVolume.dV gy) a u

end Panels
end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.NormalCover.Panels.coeff_continuous
#print axioms KT3.SerreRestriction.NormalCover.Panels.metric_inner
#print axioms KT3.SerreRestriction.NormalCover.Panels.metric_outer
