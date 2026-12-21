import EstimateFromFrames
import FrameCoordinates
import ANNS.ChapterIII.SmoothMetricExists

/-! # Proposition 4.1 on the given adapted cover

The cotangent coordinates, auxiliary metric, bundle atlas, partition of
unity and local first-order systems are all constructed in the proof. -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000

open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual HolBundle
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
open AnalyticGeometry.Picard.Torus (realEquiv)

namespace KT3.LaurentFamily
noncomputable section

open KahlerOne
variable {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  [SecondCountableTopology X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  [SecondCountableTopology Y]
  {J Q : Type} {U : J → Opens Y} {A : Atlas Y} {AX : Atlas X}
  {q : ℕ} {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)} {i : A.object ⟶ AX.object}

variable (hi : ClosedEmbedding.Presentation i)
  (gx : Fundamental.Metric bx) (hx : gx.Kahler)
  (gy : Fundamental.Metric by') (hy : gy.Kahler)

open ANNS ANNS.SmoothBundle ANNS.SmoothBundle.CoordinateCover Bundle
open scoped ContDiff Manifold
attribute [local instance] KahlerOne.finite

open SerreRestriction NormalCover Laurent Leading
open Transverse
set_option synthInstance.maxSize 65536


variable [Fintype J]

open StepTwo SobolevMatch HolBundle.Presentation

include hi hx hy in
theorem uniform_adapted
    (P : ProductCover i U (q+1))
    (hc : ∀ j, Convex ℝ (P.d j '' (U j : Set Y)))
    (hne : ∀ j, (U j : Set Y).Nonempty)
    {V : J → Set Y} (full : ∀ p, ∃ j, p ∈ V j) (E : P.Extension V)
    (cov : iSup U = ⊤) (N : Edges U Torus) (cl : Cech.Closed N) (hn : P.Normalized N)
    (noExt : ∀ m : ℕ, 0 < m → ∀ u, pullUnit i u ≠ m • Cech.classOf cov N cl) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ P.Bound cov C ρ := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let := Atlas.Paired.charted bx
  let := Atlas.Paired.smooth bx ∞
  let L := CanonicalDual.dualPresentation (idealLine hi bx by')
  let h := L.metric_exists_countable.some
  let D := FormTopology.canonical L
  let := FrameTransition.smooth_native bx D (q+1+1) (q+1)
  exact uniform_from_frames hi gx hx gy hy (FrameTransition.coverNative bx D (q+1+1) (q+1))
    h D (FrameTransition.frames bx D (q+1+1) (q+1)) P hc hne full E cov N cl hn noExt

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.uniform_adapted
