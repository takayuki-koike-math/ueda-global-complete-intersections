import CutoffSection
import PanelOneForm

/-! # The real-linear pullback family on the fixed metric tube

One cutoff for every parameter gives agreement on the closed tube of
half the available radius, including agreement of all derivatives there.
-/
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


open ANNS.ManifoldSimplexCurrents ANNS.ManifoldFormMaps ANNS.ChapterIII
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

namespace Projected
variable (by' : A.Pure (q+1)) {G : Type} [AddCommGroup G] [Module ℝ G]

theorem open_region :
    IsOpen {x | radius hi gx by' x < bound hi gx by'} := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  exact isOpen_lt (metricTube hi gx by').radius_continuous continuous_const

theorem proj_smooth :
    letI := bx.charted
    letI := by'.charted
    ContMDiffOn 𝓘(ℝ,H (q+1+1)) 𝓘(ℝ,H (q+1)) ∞ (projection hi gx by')
      {x | radius hi gx by' x < bound hi gx by'} := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let T := metricTube hi gx by'
  exact fun _ hx => (T.N.projection_smoothAt T.z (T.in_tube hx)).contMDiffWithinAt

theorem half_lt : bound hi gx by' / 2 < bound hi gx by' := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  exact half_lt_self (metricTube hi gx by').pos

def cutoff :
    letI := bx.charted
    Cutoff (H (q+1+1)) {x | radius hi gx by' x ≤ bound hi gx by' / 2}
      {x | radius hi gx by' x < bound hi gx by'} := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  exact Classical.choice (Cutoff.exists_cutoff
    (isClosed_le (metricTube hi gx by').radius_continuous continuous_const)
    (open_region hi gx by') (fun _ h => lt_of_le_of_lt h (half_lt hi gx by')))

variable (η : letI := by'.charted; G →ₗ[ℝ] Section (E := H (q+1)) (M := Y) 1)
    (hη : letI := by'.charted
          ∀ v p, ContDiffOn ℝ ∞ (coordinate (by'.coord p) (η v)) (by'.coord p).target)
    (v : G) {x : X}

def extend :
    letI := bx.charted
    G →ₗ[ℝ] Section (E := H (q+1+1)) (M := X) 1 := by
  let := by'.charted
  let := bx.charted
  exact (cutoff hi gx by').extend (projection hi gx by') η

theorem germ (hx : radius hi gx by' x ≤ bound hi gx by' / 2) :
    letI := bx.charted
    letI := by'.charted
    ∀ᶠ z in 𝓝 x, extend hi gx by' η v z =
      sectionPullback (V := H (q+1+1)) (projection hi gx by') (η v) z := by
  let := by'.charted
  let := bx.charted
  exact (cutoff hi gx by').germ (projection hi gx by') η v hx

theorem eq (hx : radius hi gx by' x ≤ bound hi gx by' / 2) :
    letI := bx.charted
    letI := by'.charted
    extend hi gx by' η v x =
      sectionPullback (V := H (q+1+1)) (projection hi gx by') (η v) x :=
  (germ hi gx by' η v hx).self_of_nhds

include hη in
theorem smooth (j : letI := bx.charted; (centers bx).Index) :
    letI := bx.charted
    let c := (centers bx).chart j
    ContDiffOn ℝ ∞ (coordinate c (extend hi gx by' η v)) c.target := by
  let := by'.charted
  let := by'.real ∞
  let := bx.charted
  let := bx.real ∞
  exact (cutoff hi gx by').coordinate_smooth (projection hi gx by') η v
    ((centers bx).modelCover.chart_smooth j) (open_region hi gx by') (proj_smooth hi gx by')
    (fun y => ⟨by'.coord y,
      IsManifold.subset_maximalAtlas ((by'.mem_atlas).mpr (by'.admitted y)),
      by'.mem y,hη v y⟩)

def test : NormalCover.Panels.Test bx := by
  let := bx.charted
  let := bx.real ∞
  exact ofScalarSection (centers bx) (extend hi gx by' η v) (smooth hi gx by' η hη v)

theorem test_eq :
    letI := bx.charted
    letI := bx.real ∞
    scalarForm (centers bx) (test hi gx by' η hη v) = extend hi gx by' η v := by
  let := bx.charted
  let := bx.real ∞
  exact scalarForm_ofScalarSection (centers bx) _ (smooth hi gx by' η hη v)

theorem coordinate_germ (j : letI := bx.charted; (centers bx).Index) (p : Y)
    (hx : radius hi gx by' x ≤ bound hi gx by' / 2)
    (hj : letI := bx.charted; x ∈ ((centers bx).chart j).source)
    (hp : projection hi gx by' x ∈ (by'.coord p).source) :
    letI := bx.charted
    letI := by'.charted
    let c := (centers bx).chart j
    coordinate c (extend hi gx by' η v) =ᶠ[𝓝 (c x)]
      FormPullback.pullback ((by'.coord p) ∘ projection hi gx by' ∘ c.symm)
        (coordinate (by'.coord p) (η v)) := by
  let := by'.charted
  let := by'.real ∞
  let := bx.charted
  let := bx.real ∞
  let c := (centers bx).chart j
  refine (cutoff hi gx by').coordinate_germ (projection hi gx by') η v
    ((centers bx).modelCover.chart_smooth j)
    (IsManifold.subset_maximalAtlas ((by'.mem_atlas).mpr (by'.admitted p)))
    (c.map_source hj) ?_ (open_region hi gx by') ?_ (proj_smooth hi gx by') ?_
  · rwa [c.left_inv hj]
  · rw [c.left_inv hj]
    exact hx.trans_lt (half_lt hi gx by')
  · rw [c.left_inv hj]
    exact hx

end Projected
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.Projected.open_region
#print axioms KT3.SerreRestriction.Projected.proj_smooth
#print axioms KT3.SerreRestriction.Projected.half_lt
#print axioms KT3.SerreRestriction.Projected.cutoff
#print axioms KT3.SerreRestriction.Projected.extend
#print axioms KT3.SerreRestriction.Projected.germ
#print axioms KT3.SerreRestriction.Projected.eq
#print axioms KT3.SerreRestriction.Projected.smooth
#print axioms KT3.SerreRestriction.Projected.test
#print axioms KT3.SerreRestriction.Projected.test_eq
#print axioms KT3.SerreRestriction.Projected.coordinate_germ
