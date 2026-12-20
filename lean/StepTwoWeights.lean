import PolePartition
import ProjectedParallel
import RotatedReading
import DenseForm

/-! # A partition on the closed tube and common adapted balls -/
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
set_option maxHeartbeats 2500000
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


open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII.OrderedCech ANNS.ChapterIII.FiberExpansion
open NormalCover
open Leading Laurent Set
open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
variable [SecondCountableTopology X] [T2Space Y]

namespace StepTwo
variable {J : Type} [Fintype J] {W : J → Set X}
    (gy : Fundamental.Metric by')

abbrev Weights (i : A.object ⟶ AX.object) (bx : AX.Pure (q+1+1)) (W : J → Set X) := by
  let := bx.charted
  exact PolePartition (M := X) (H (q+1+1)) (range (i.val.base : Y → X)) W

def weights (hi : ClosedEmbedding.Presentation i) (bx : AX.Pure (q+1+1)) (ho : ∀ j, IsOpen (W j))
    (hW : range (i.val.base : Y → X) ⊆ ⋃ j, W j) : Weights i bx W := by
  let := bx.charted
  let := bx.real ∞
  exact PolePartition.ofCover (M := X) _ hi.closed.isClosed_range ho hW

variable (P : Weights i bx W)

omit [SecondCountableTopology X] [T2Space Y] in
theorem small_tubes (by' : A.Pure (q+1)) :
    letI := bx.charted
    ∀ᶠ t in 𝓝[>] (0 : ℝ), {x | radius hi gx by' x ≤ t} ⊆ P.region := by
  let := bx.charted
  let := by'.charted
  let := bx.real ∞
  let D := metricTube hi gx by'
  by_cases h : (P.regionᶜ).Nonempty
  · obtain ⟨x,hx,hm⟩ := P.open_region.isClosed_compl.isCompact.exists_isMinOn h
      D.radius_continuous.continuousOn
    have hp := D.positive (fun h' => hx (P.sub_region h'))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with t ht
    intro y hy
    by_contra h'
    exact ht.not_ge ((hm (show y ∈ P.regionᶜ from h')).trans hy)
  · exact Eventually.of_forall fun _ _ _ => by_contra fun hn => h ⟨_,hn⟩

def regularSet (i : A.object ⟶ AX.object) (bx : AX.Pure (q+1+1)) (j : chartIndex bx)
    (U : Set (H (q+1+1))) := U ∩ (PoleChart.chosen bx j).symm ⁻¹' (range (i.val.base : Y → X))ᶜ

include hi in
omit [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] in
theorem open_dense (by' : A.Pure (q+1)) (j : chartIndex bx) {U : Set (H (q+1+1))}
    (ho : IsOpen U) (ht : U ⊆ (PoleChart.chosen bx j).target) :
    IsOpen (regularSet i bx j U) ∧ U ⊆ closure (regularSet i bx j U) := by
  let c := PoleChart.chosen bx j
  have hZ : IsClosed (range (i.val.base : Y → X)) := hi.closed.isClosed_range
  refine ⟨(c.symm.continuousOn.mono ht).isOpen_inter_preimage ho hZ.isOpen_compl,?_⟩
  intro z hz
  rw [mem_closure_iff]
  intro O hO hm
  have hc := (c.continuousOn.isOpen_inter_preimage c.open_source (hO.inter ho))
  have hz' : c.symm z ∈ c.source ∩ c ⁻¹' (O ∩ U) :=
    ⟨c.map_target (ht hz),by simpa only [mem_preimage,c.right_inv (ht hz)] using
      (show z ∈ O ∩ U from ⟨hm,hz⟩)⟩
  have hd := dense_outside_pure hi bx by' (c.symm z)
  obtain ⟨x,hx,h⟩ := mem_closure_iff.mp hd _ hc hz'
  exact ⟨c x,hx.2.1,hx.2.2,show c.symm (c x) ∉ range (i.val.base : Y → X) by
    rw [c.left_inv hx.1]; exact h⟩

variable {x : X} (v : Space gy) (w : HolOne bx)
    (j : chartIndex bx) (R : ResidueStalks.Patch i bx by')
    (hX : gx.Kahler) (hY : gy.Kahler)
    (ho : ∀ k, IsOpen (W k))
    (hx : radius hi gx by' x ≤ bound hi gx by' / 2)
    (hp : letI := bx.charted; x ∈ P.region) (hj : x ∈ domain R j)

include hX hY ho hx hp hj in
theorem weighted_ball (a : ℂ) (ha : ‖a‖ = 1) :
    letI := bx.charted
    let c := PoleChart.chosen bx j
    ∃ δ : ℝ, 0 < δ ∧
      let U := Metric.ball (c x) δ
      U ⊆ PoleChart.T R j ∧
      IsOpen (regularSet i bx j U) ∧ U ⊆ closure (regularSet i bx j U) ∧
      (∀ k, ContDiffOn ℝ ∞ (P.χ k ∘ c.symm) U) ∧
      (∀ z ∈ U, (∀ k ∈ P.active x, c.symm z ∈ W k) ∧
        (∀ k ∉ P.active x, P.χ k (c.symm z) = 0) ∧
        ∑ k ∈ P.active x, P.χ k (c.symm z) = 1) ∧
      ∃ T : TubeFrame U (coordinate c (Projected.connection hi gx gy v))
          (-(coordinate c (mixed bx w))), T.ε (c x) = a := by
  let := bx.charted
  let := bx.real ∞
  intro c
  obtain ⟨U,hU,hm,ht,T,hT⟩ := Projected.local_frame hi gx gy hX hY v w j hx hj.1 a ha
  have he := P.fixed_region ho hp
  have hx' : c.symm (c x) = x := c.left_inv hj.1
  have h := (c.symm.continuousAt (c.map_source hj.1)).preimage_mem_nhds (hx'.symm ▸ he :
    ∀ᶠ y in 𝓝 (c.symm (c x)), (∀ k ∈ P.active x, y ∈ W k) ∧
      (∀ k ∉ P.active x, P.χ k y = 0) ∧ ∑ k ∈ P.active x, P.χ k y = 1)
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (hU.mem_nhds hm)
    (inter_mem ((PoleChart.openT R j).mem_nhds (PoleChart.memT R j hj)) h))
  have hsub : Metric.ball (c x) δ ⊆ U := hs.trans inter_subset_left
  obtain ⟨hv,hd⟩ := open_dense hi by' j Metric.isOpen_ball (hsub.trans ht)
  refine ⟨δ,hδ,fun _ hz => (hs hz).2.1,hv,hd,?_,fun _ hz => (hs hz).2.2,
    T.restrict hsub,hT⟩
  exact fun k => (P.coordinate k (PoleChart.chart_mem bx j)).mono (hsub.trans ht)

include hX hY ho in
/-- For every sufficiently small radius the same partition works for
all points of the closed tube and every prescribed unit initial value. -/
theorem cover_small :
    letI := bx.charted
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x : X, radius hi gx by' x ≤ t →
      ∃ (j : chartIndex bx) (R : ResidueStalks.Patch i bx by'), x ∈ domain R j ∧
      ∀ (v : Space gy) (w : HolOne bx) (a : ℂ), ‖a‖ = 1 →
      let c := PoleChart.chosen bx j
      ∃ δ : ℝ, 0 < δ ∧
        let U := Metric.ball (c x) δ
        U ⊆ PoleChart.T R j ∧
        IsOpen (regularSet i bx j U) ∧ U ⊆ closure (regularSet i bx j U) ∧
        (∀ k, ContDiffOn ℝ ∞ (P.χ k ∘ c.symm) U) ∧
        (∀ z ∈ U, (∀ k ∈ P.active x, c.symm z ∈ W k) ∧
          (∀ k ∉ P.active x, P.χ k (c.symm z) = 0) ∧
          ∑ k ∈ P.active x, P.χ k (c.symm z) = 1) ∧
        ∃ T : TubeFrame U (coordinate c (Projected.connection hi gx gy v))
            (-(coordinate c (mixed bx w))), T.ε (c x) = a := by
  let := bx.charted
  let := bx.real ∞
  let := by'.charted
  have hpos : 0 < bound hi gx by' / 2 := half_pos (metricTube hi gx by').pos
  filter_upwards [small_tubes hi gx P by',mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hpos)]
    with t ht h
  intro y hy
  obtain ⟨R,hR⟩ := ResidueStalks.Patch.exists_at hi bx by' y
  obtain ⟨j,hj⟩ := (centers bx).modelCover.covers y
  exact ⟨j,R,⟨hj,hR⟩,fun v w a ha =>
    weighted_ball hi gx gy P v w j R hX hY ho (hy.trans h.le) (ht hy) ⟨hj,hR⟩ a ha⟩

end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.small_tubes
#print axioms KT3.SerreRestriction.StepTwo.open_dense
#print axioms KT3.SerreRestriction.StepTwo.weighted_ball
#print axioms KT3.SerreRestriction.StepTwo.cover_small
