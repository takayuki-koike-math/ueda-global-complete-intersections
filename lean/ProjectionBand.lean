import NormalCylinder
import StepTwoWeights
import OpenWindows

/-! # Projection cylinders adapted simultaneously to a chart and a finite family of weights -/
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
set_option maxHeartbeats 1250000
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
variable {J Q : Type} {O : J → Opens Y} {F : LaurentFamily A O Q}

namespace StepTwo

variable (by' : A.Pure (q+1))

/-- A single coordinate cylinder with all active weights defined over the base ball. -/
structure Band (O : J → Opens Y) (a : Finset J) (p : Y) (j : chartIndex bx)
    (U : Set (H (q+1+1))) where
  base : Set (H (q+1))
  op : IsOpen base
  conn : _root_.IsPreconnected base
  center : by'.coord p p ∈ base
  target : base ⊆ (by'.coord p).target
  shared : ∀ z ∈ base, ∀ l ∈ a, (by'.coord p).symm z ∈ O l
  r : ℝ
  pos : 0 < r
  le : r ≤ bound hi gx by'
  sub : ∀ x : X, radius hi gx by' x < r → projection hi gx by' x ∈ (by'.coord p).symm '' base →
    x ∈ (PoleChart.chosen bx j).source ∧ PoleChart.chosen bx j x ∈ U

variable {hi gx by'} {a : Finset J} {p : Y} {j : chartIndex bx} {U : Set (H (q+1+1))}
namespace Band
variable (B : Band hi gx by' O a p j U)

def foot := (by'.coord p).symm '' B.base
def region := {x : X | radius hi gx by' x < B.r ∧ projection hi gx by' x ∈ B.foot}
def domain := PoleChart.chosen bx j '' B.region

theorem open_region : IsOpen B.region := by
  let := bx.charted
  let := bx.real ∞
  let := by'.charted
  exact (metricTube hi gx by').open_cylinder
    ((by'.coord p).symm.isOpen_image_of_subset_source B.op B.target) B.le

theorem mem_origin : i.val.base p ∈ B.region := by
  let := bx.charted
  let := bx.real ∞
  let := by'.charted
  exact (metricTube hi gx by').cylinder_axis B.pos
    (show p ∈ B.foot from ⟨_,B.center,(by'.coord p).left_inv (by'.mem p)⟩)

theorem chart {x : X} (hx : x ∈ B.region) :
    x ∈ (PoleChart.chosen bx j).source ∧ PoleChart.chosen bx j x ∈ U :=
  B.sub x hx.1 hx.2

theorem inside : B.domain ⊆ U := by
  rintro _ ⟨x,hx,rfl⟩
  exact (B.chart hx).2

theorem origin : PoleChart.chosen bx j (i.val.base p) ∈ B.domain :=
  ⟨_,B.mem_origin,rfl⟩

theorem from_chart {x : X} (hx : x ∈ (PoleChart.chosen bx j).source)
    (h : PoleChart.chosen bx j x ∈ B.domain) : x ∈ B.region := by
  obtain ⟨y,hy,he⟩ := h
  rwa [← (PoleChart.chosen bx j).injOn (B.chart hy).1 hx he]

theorem open_domain : IsOpen B.domain :=
  (PoleChart.chosen bx j).isOpen_image_of_subset_source B.open_region fun _ h => (B.chart h).1

theorem connected : _root_.IsPreconnected B.domain := by
  let := bx.charted
  let := bx.real ∞
  let := by'.charted
  have h : _root_.IsPreconnected B.foot :=
    B.conn.image _ ((by'.coord p).symm.continuousOn.mono B.target)
  have hr : _root_.IsPreconnected B.region := (metricTube hi gx by').cylinder_connected
    h hi.closed.continuous B.pos B.le
  exact hr.image _ ((PoleChart.chosen bx j).continuousOn.mono fun _ hx => (B.chart hx).1)

end Band

variable [T2Space Y] (hi gx by' O)
theorem make_band (a : Finset J) (p : Y) (j : chartIndex bx)
    (hp : i.val.base p ∈ (PoleChart.chosen bx j).source)
    (ha : ∀ k ∈ a, p ∈ O k) (hU : U ∈ 𝓝 (PoleChart.chosen bx j (i.val.base p))) :
    Nonempty (Band hi gx by' O a p j U) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let c := PoleChart.chosen bx j
  let d := by'.coord p
  let T := metricTube hi gx by'
  let W := c.source ∩ c ⁻¹' interior U
  have hW : IsOpen W := c.continuousOn.isOpen_inter_preimage c.open_source isOpen_interior
  have hm : i.val.base p ∈ W := ⟨hp,mem_interior_iff_mem_nhds.mpr hU⟩
  obtain ⟨S,hS,r,hr,hr',hs⟩ := T.cylinder_basis hW p hm
  have he : ∀ᶠ y in 𝓝 p, ∀ k ∈ a, y ∈ O k :=
    (eventually_all_finset a).mpr fun k hk => (O k).isOpen.eventually_mem (ha k hk)
  have hd := d.map_source (by'.mem p)
  have h : Tendsto d.symm (𝓝 (d p)) (𝓝 p) := by
    simpa only [d.left_inv (by'.mem p)] using (d.continuousAt_symm hd).tendsto
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (d.open_target.mem_nhds hd)
    (h.eventually ((show ∀ᶠ y in 𝓝 p, y ∈ S from hS).and he)))
  refine ⟨⟨_,Metric.isOpen_ball,(convex_ball _ _).isPreconnected,Metric.mem_ball_self hδ,
    hb.trans inter_subset_left,fun _ hz => (hb hz).2.2,r,hr,hr',?_⟩⟩
  rintro x hx ⟨z,hz,hz'⟩
  have hy : projection hi gx by' x ∈ S := hz' ▸ (hb hz).2.1
  have hh := hs (show x ∈ T.cylinder S r from ⟨hx,hy⟩)
  exact ⟨hh.1,interior_subset hh.2⟩

end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.Band.open_domain
#print axioms KT3.SerreRestriction.StepTwo.Band.connected
#print axioms KT3.SerreRestriction.StepTwo.make_band
