import MetricSides
import DiskShrunk

/-! # One family of local frame data for the two metric Stokes domains -/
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

include hp hr in
theorem sphere_projection (V : Angle (i := i) gx by') (p : Y × ℝ) :
    projection hi gx by' (sphere (i := i) gx by' V t p) = p.1 := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  exact AngularFrame.projection_circle V (metricTube hi gx by') hp hr p

variable (gy : Fundamental.Metric by') (V : Angle (i := i) gx by')
    (j : Y × ℝ → (outerDomain hi gx by' U hU hp hr).C.Index)
    (v : Y × ℝ → Fin (2*(q+1)+1) → H (q+1+1))

/-- The same horizontal and unsigned angular vectors are used for both
sides. Local data depend only on the neighborhoods U y of points of Y. -/
def BaseReadings : Prop :=
  letI := by'.charted
  letI := bx.charted
  letI := bx.real ∞
  letI := borel Y
  letI : BorelSpace Y := ⟨rfl⟩
  (∀ p, sphere (i := i) gx by' V t p ∈ ((centers bx).chart (j p)).source) ∧
  ∀ y, Nonempty (AngularFrame.BasePatch gy (centers bx) j v bx.positiveAtlas V t (U y))

theorem BaseReadings.both (D : BaseReadings hi gx by' U hU hp hr gy V j v) :
    letI := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    Face.LocalAtlas gy (outerDomain hi gx by' U hU hp hr).C
      (sphere (i := i) gx by' V t) .outside t j v (outerDomain hi gx by' U hU hp hr).D ∧
    Face.LocalAtlas gy (innerDomain hi gx by' U hU hp hr).C
      (sphere (i := i) gx by' V t) .inside t j v (innerDomain hi gx by' U hU hp hr).D := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let T := metricTube hi gx by'
  obtain ⟨hs,hd⟩ := D
  exact ⟨AngularFrame.outerShrunk (A := bx.positiveAtlas) (V := V) (T := T)
    (U := U) (hU := hU) (ht := hp) (hr := hr) (Atlas.Pure.paired_dim _) hs hd,
    AngularFrame.innerShrunk (A := bx.positiveAtlas) (V := V) (T := T)
    (U := U) (hU := hU) (ht := hp) (hr := hr) (Atlas.Pure.paired_dim _) hs hd⟩

end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.sphere_projection
#print axioms KT3.SerreRestriction.BaseReadings.both
