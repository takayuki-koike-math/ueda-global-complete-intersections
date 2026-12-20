import MetricDomains

/-! # The two Stokes boundaries are the very same metric sphere -/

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
variable (by' : A.Pure (q+1)) (U : Y → Set Y) (hU : ∀ y, U y ∈ 𝓝 y)
    {t : ℝ} (hp : 0 < t) (hr : t < bound hi gx by')

theorem outerBoundary :
    (outerDomain hi gx by' U hU hp hr).D.boundary = {x | radius hi gx by' x = t} := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let T := metricTube hi gx by'
  exact (bx.positiveAtlas.level_boundary (T.radius_continuous.sub continuous_const)
    (fun x => T.localChart U hU hr x (T.outerChart bx.positiveAtlas
      (Atlas.Pure.paired_dim _) hp hr x))).trans
      (Set.ext fun _ => sub_eq_zero)

theorem innerBoundary :
    (show Set X from (innerDomain hi gx by' U hU hp hr).D.boundary) =
      {x | radius hi gx by' x = t} := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let T := metricTube hi gx by'
  exact (bx.positiveAtlas.level_boundary (continuous_const.sub T.radius_continuous)
    (fun x => T.localChart U hU hr x (T.innerChart bx.positiveAtlas
      (Atlas.Pure.paired_dim _) hp hr x))).trans
      (Set.ext fun _ => sub_eq_zero.trans eq_comm)

theorem sameBoundary :
    (show Set X from (innerDomain hi gx by' U hU hp hr).D.boundary) =
      (outerDomain hi gx by' U hU hp hr).D.boundary :=
  (innerBoundary hi gx by' U hU hp hr).trans (outerBoundary hi gx by' U hU hp hr).symm

abbrev Angle :=
  letI := by'.charted
  letI := bx.charted
  letI := bx.real ∞
  AngularFrame (Y := Y) (M := X) gx.nativeMetric (H (q+1)) (i.val.base : Y → X)

def sphere (V : Angle (i := i) gx by') (t : ℝ) : Y × ℝ → X := by
  letI := by'.charted
  letI := bx.charted
  letI := bx.real ∞
  exact V.circle t

theorem sphere_bij (V : Angle (i := i) gx by') :
    Set.BijOn (sphere (i := i) gx by' V t) (Set.univ ×ˢ Set.Ico (0:ℝ) (2 * Real.pi))
      (outerDomain hi gx by' U hU hp hr).D.boundary := by
  rw [outerBoundary]
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let T := metricTube hi gx by'
  exact ⟨fun p _ => V.radius T hp.le hr.le p, V.injective T hp hr.le,
    fun _ hx => V.onto T hr hx⟩

end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.sameBoundary
#print axioms KT3.SerreRestriction.sphere_bij
