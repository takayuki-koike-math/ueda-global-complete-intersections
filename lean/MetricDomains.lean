import MetricDisk
import LevelFootprint
import NormalPlane
import DiskAngular

/-! # Inner and outer Stokes domains in the same metric tube -/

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

variable {X Y : TopCat.{0}} [SecondCountableTopology X]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS EmbeddedBoundary LaurentFamily
variable (by' : A.Pure (q+1))

def radius : X → ℝ := by
  letI := by'.charted
  letI := bx.charted
  letI := bx.real ∞
  exact (metricTube hi gx by').radius

def bound : ℝ := by
  letI := by'.charted
  letI := bx.charted
  letI := bx.real ∞
  exact (metricTube hi gx by').bound

def centers (bx : AX.Pure (q+1+1)) :
    letI := bx.charted
    SmoothBundle.AdaptedCenters (E := H (q+1+1)) (Fin 1 → ℂ) (Trivial X (Fin 1 → ℂ)) := by
  letI := bx.charted
  exact Classical.choice (SmoothBundle.nonempty_adaptedCenters _ _)

variable (U : Y → Set Y) (hU : ∀ y, U y ∈ 𝓝 y) {t : ℝ} (hp : 0 < t) (hr : t < bound hi gx by')

def outerDomain : Exterior {x | 0 ≤ radius hi gx by' x - t} (2*(q+1)) := by
  letI := by'.charted
  letI := bx.charted
  letI := bx.real ∞
  let T := metricTube hi gx by'
  exact {
    E := H (q+1+1), ι := X, C := centers bx, K := CompactExhaustion.choice X,
    D := bx.positiveAtlas.level (T.radius_continuous.sub continuous_const)
      (fun x => T.localChart U hU hr x (T.outerChart bx.positiveAtlas (ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.paired_dim _) hp hr x)) }

def innerDomain : TubeAmbient := by
  letI := by'.charted
  letI := bx.charted
  letI := bx.real ∞
  let T := metricTube hi gx by'
  exact {
    E := H (q+1+1), M := X, ι := X, n := 2*(q+1),
    Ω := {x | 0 ≤ t - T.radius x}, C := centers bx, K := CompactExhaustion.choice X,
    D := bx.positiveAtlas.level (continuous_const.sub T.radius_continuous)
      (fun x => T.localChart U hU hr x (T.innerChart bx.positiveAtlas (ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.paired_dim _) hp hr x)) }

def frame :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    AngularFrame (Y := Y) (M := X) gx.nativeMetric (H (q+1)) (i.val.base : Y → X) := by
  letI := by'.charted
  letI := bx.charted
  letI := bx.real ∞
  have hd : Module.finrank ℝ (H (q+1+1)) = Module.finrank ℝ (H (q+1)) + 2 := by
    rw [Atlas.Pure.paired_dim, Atlas.Pure.paired_dim]
    omega
  exact Classical.choice (show Nonempty (AngularFrame (Y := Y) (M := X)
      gx.nativeMetric (H (q+1)) (i.val.base : Y → X)) by
    obtain ⟨e,hb,hl⟩ := exists_plane (Y := Y) (M := X) gx.nativeMetric
      ((embedded hi).real by' bx) hd
    exact ⟨⟨e,hb,hl⟩⟩)

end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.outerDomain
#print axioms KT3.SerreRestriction.innerDomain
#print axioms KT3.SerreRestriction.frame
