import PatchFaceValue
import PatchChartDerivative

/-! # The actual integration chart to residue chart transition on the metric sphere -/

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

open LaurentFamily
variable (gy : Fundamental.Metric by') (u : HolOne bx) (a : PoleForm hi bx by')
    {P : Normal.Patch Y (q+1)} {t : ℝ}
    (U : Y → Set Y) (hU : ∀ y, U y ∈ 𝓝 y) (hp : 0 < t) (hr : t < bound hi gx by')


open ANNS.ChartTangentMaps

namespace MetricRead
variable {hi gx gy U hU hp hr}
    (R : MetricRead hi gx gy U hU hp hr P) (y : Y) (l : ℝ)
    (Q : ResidueStalks.Patch i bx by')
    (hm : sphere gx by' R.V t (y,l) ∈ Q.U)
    (ht : Q.gradient (sphere gx by' R.V t (y,l)) Q.w ≠ 0)

omit [SecondCountableTopology X] [T2Space Y] in
theorem sphere_source :
    sphere gx by' R.V t (y,l) ∈ (R.measured.F.C.chart (R.j y l)).source := by
  let _ := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  exact Face.LocalAtlas.source R.panels (y,l)

omit [SecondCountableTopology X] [T2Space Y] in
theorem sphere_target :
    R.measured.y y l ∈ (R.measured.F.C.chart (R.j y l)).target :=
  (R.measured.F.C.chart (R.j y l)).map_source (R.sphere_source y l)

omit [SecondCountableTopology X] [T2Space Y] in
theorem sphere_point :
    (R.measured.F.C.chart (R.j y l)).symm (R.measured.y y l) =
      sphere gx by' R.V t (y,l) :=
  (R.measured.F.C.chart (R.j y l)).left_inv (R.sphere_source y l)

include hm in
omit [SecondCountableTopology X] [T2Space Y] in
theorem sphere_mem :
    (R.measured.F.C.chart (R.j y l)).symm (R.measured.y y l) ∈ Q.U :=
  Set.mem_of_eq_of_mem (R.sphere_point y l) hm

def shift : R.measured.F.E ≃L[ℝ] H (q+1+1) := by
  letI := bx.charted
  letI := bx.real ∞
  exact changeEquiv (R.measured.F.C.chart (R.j y l)) (bx.coord Q.q)
    (R.measured.F.C.modelCover.chart_smooth (R.j y l))
    (IsManifold.subset_maximalAtlas ((bx.mem_atlas).mpr (bx.admitted Q.q)))
    (R.sphere_target y l) (Q.sourceX (R.sphere_mem y l Q hm))

def patchFaceRead :
    PatchFaceRead hi gx gy R.measured.charts (R.j y l) (R.measured.y y l) := by
  letI := bx.charted
  letI := bx.real ∞
  have hd : bx.coord Q.q ∈ IsManifold.maximalAtlas 𝓘(ℝ,H (q+1+1)) ∞ X :=
    IsManifold.subset_maximalAtlas ((bx.mem_atlas).mpr (bx.admitted Q.q))
  refine ⟨Q,R.sphere_mem y l Q hm,R.sphere_target y l,R.shift y l Q hm,?_,?_,?_⟩
  · exact (ANNS.SmoothChartLocalLp.transition_smooth (R.measured.F.C.chart (R.j y l))
      (bx.coord Q.q) (R.measured.F.C.modelCover.chart_smooth (R.j y l)) hd).mono
        (fun _ hy => ⟨hy.1,Q.sourceX hy.2.1⟩)
  · exact changeEquiv_eq _ _ (R.measured.F.C.modelCover.chart_smooth (R.j y l))
      hd (R.sphere_target y l) (Q.sourceX (R.sphere_mem y l Q hm))
  · change Q.gradient ((R.measured.F.C.chart (R.j y l)).symm (R.measured.y y l)) Q.w ≠ 0
    rw [R.sphere_point]
    exact ht

end MetricRead
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.MetricRead.sphere_point
#print axioms KT3.SerreRestriction.MetricRead.shift
#print axioms KT3.SerreRestriction.MetricRead.patchFaceRead
