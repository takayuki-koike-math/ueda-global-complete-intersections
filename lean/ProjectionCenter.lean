import ProjectionCutoff
import PoleLocal
import PanelProjectedTest

/-! # Reading the actual projected test at the zero section -/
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
variable {G : Type} [AddCommGroup G] [Module ℝ G]

open NormalCover PoleChart
variable (Q : ResidueStalks.Patch i bx by') (j : chartIndex bx) {y : Y}

theorem projection_derivative (hy : i.val.base y ∈ domain Q j) :
    let c := chosen bx j
    fderiv ℝ ((by'.coord Q.p) ∘ projection hi gx by' ∘ c.symm) (c (i.val.base y)) =
      Q.project hy.2 (linear Q j (i.val.base y)) (ContinuousLinearEquiv.refl ℝ (H (q+1)))
        (projection hi gx by') := by
  let := bx.charted
  let := bx.real ∞
  let := by'.charted
  let := by'.real ∞
  let c := chosen bx j
  let x : X := i.val.base y
  let d := bx.coord Q.q
  let f := by'.coord Q.p ∘ projection hi gx by' ∘ d.symm
  have hp : projection hi gx by' (d.symm (d x)) ∈ (by'.coord Q.p).source := by
    rw [d.left_inv (Q.sourceX hy.2),projection_image]
    exact Q.domain hy.2
  have ht : ContMDiffAt 𝓘(ℝ,H (q+1+1)) 𝓘(ℝ,H (q+1)) ∞ (projection hi gx by')
      (d.symm (d x)) := by
    rw [d.left_inv (Q.sourceX hy.2)]
    exact projection_smooth hi gx by' y
  have hf : ContDiffAt ℝ ∞ f (d x) :=
    pullback_chart_smooth
      (IsManifold.subset_maximalAtlas ((bx.mem_atlas).mpr (bx.admitted Q.q)))
      (IsManifold.subset_maximalAtlas ((by'.mem_atlas).mpr (by'.admitted Q.p)))
      (d.map_source (Q.sourceX hy.2)) hp ht
  have hφ : φ Q j (c x) = d x := congrArg d (c.left_inv hy.1)
  have hg : by'.coord Q.p ∘ projection hi gx by' ∘ c.symm =ᶠ[𝓝 (c x)] f ∘ φ Q j := by
    filter_upwards [(openT Q j).eventually_mem (memT Q j hy)] with z hz
    exact congrArg (by'.coord Q.p ∘ projection hi gx by') (d.left_inv (Q.sourceX hz.2)).symm
  have hd : DifferentiableAt ℝ f (φ Q j (c x)) := by
    rw [hφ]
    exact hf.differentiableAt (by simp)
  change fderiv ℝ _ (c x) = _
  rw [hg.fderiv_eq,fderiv_comp _ hd (diff Q j (memT Q j hy)),hφ,PoleChart.derivative Q j hy]
  rfl

variable (η : letI := by'.charted; G →ₗ[ℝ] Section (E := H (q+1)) (M := Y) 1)
    (hη : letI := by'.charted
          ∀ v p, ContDiffOn ℝ ∞ (coordinate (by'.coord p) (η v)) (by'.coord p).target)
    (v : G) {x : X}

theorem coordinate_center (hy : i.val.base y ∈ domain Q j) :
    letI := bx.charted
    letI := by'.charted
    let c := (centers bx).chart j
    coordinate c (extend hi gx by' η v) (c (i.val.base y)) =
      (coordinate (by'.coord Q.p) (η v) (by'.coord Q.p y)).compContinuousLinearMap
        (Q.project hy.2 (linear Q j (i.val.base y)) (ContinuousLinearEquiv.refl ℝ (H (q+1)))
          (projection hi gx by')) := by
  let := bx.charted
  let := bx.real ∞
  let := by'.charted
  let T := metricTube hi gx by'
  let c := chosen bx j
  have hr : T.radius (i.val.base y) ≤ T.bound / 2 := by
    rw [T.radius_image]
    exact (half_pos T.pos).le
  have hp : projection hi gx by' (i.val.base y) ∈ (by'.coord Q.p).source := by
    rw [projection_image]
    exact Q.domain hy.2
  refine (coordinate_germ hi gx by' η v j Q.p hr hy.1 hp).eq_of_nhds.trans ?_
  have hm : (by'.coord Q.p ∘ projection hi gx by' ∘ c.symm) (c (i.val.base y)) =
      by'.coord Q.p y := by
    rw [Function.comp_apply,Function.comp_apply,c.left_inv hy.1,projection_image]
  have hd := projection_derivative hi gx Q j hy
  change FormPullback.pullback ((by'.coord Q.p) ∘ projection hi gx by' ∘ c.symm)
    (coordinate (by'.coord Q.p) (η v)) (c (i.val.base y)) = _
  unfold FormPullback.pullback
  rw [hm,hd]

end Projected

namespace NormalCover
namespace Panels

variable {hi gx} {F : NormalCover hi gx by'} {gy : Fundamental.Metric by'}
    (P : Panels F gy) {G : Type} [AddCommGroup G] [Module ℝ G]
variable (η : letI := by'.charted; G →ₗ[ℝ] Section (E := H (q+1)) (M := Y) 1)
    (hη : letI := by'.charted
          ∀ v p, ContDiffOn ℝ ∞ (coordinate (by'.coord p) (η v)) (by'.coord p).target)
    (v : G) {x : X}

theorem projected_center (y : Y) :
    letI := by'.charted
    let B := P.atBase y
    let z := P.lift y
    let h := B.center_mem z
    let L := linear B.Q B.j (i.val.base y)
    let M := ContinuousLinearEquiv.refl ℝ (H (q+1))
    P.coeff (Projected.test hi gx by' η hη v) (P.C.first y) (z,0) =
      (coordinate (by'.coord B.Q.p) (η v) (by'.coord B.Q.p y)).compContinuousLinearMap
        (B.Q.project h.2 L M (projection hi gx by')) := by
  let := bx.charted
  let := by'.charted
  let := bx.real ∞
  let B := P.atBase y
  let z := P.lift y
  let c := (centers bx).chart B.j
  change coordinate c (scalarForm (centers bx) (Projected.test hi gx by' η hη v))
    (c (B.D.f (z,0))) = _
  rw [B.center_eq z,Projected.test_eq]
  exact Projected.coordinate_center hi gx B.Q B.j η v (B.center_mem z)

end Panels
end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.NormalCover.Panels.projected_center
#print axioms KT3.SerreRestriction.Projected.projection_derivative
#print axioms KT3.SerreRestriction.Projected.coordinate_center
