import AxisConnectionWindow
import NormalCylinder

/-! # Reaching the zero section in the overlap of two tubular charts -/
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
variable [T2Space Y]
    {J Q : Type} {O : J → Opens Y} {F : LaurentFamily A O Q}
    (s : ∀ n, F.Example n) (b : J → ℕ → ℂ) (hb : ∀ j, LocalRate s j (b j))
    (m : ℕ) (gy : Fundamental.Metric by') (v : Space gy) (w : HolOne bx)

namespace StepTwo

variable {hi gx s b m gy v w} {G G' : Data J X Y}
    (L : Local hi gx s b m gy v w G) (R : Local hi gx s b m gy v w G')


/-- A full radial cylinder over its projection, with connected base slices
for every active coefficient. The two radii need not coincide. -/
def InCylinder : Prop :=
  ∃ r : ℝ, r ≤ bound hi gx by' ∧ ∀ x : X, x ∈ (PoleChart.chosen bx L.j).source →
    PoleChart.chosen bx L.j x ∈ L.D.U →
    radius hi gx by' x < r ∧
    (∀ u : X, radius hi gx by' u < r → projection hi gx by' u = projection hi gx by' x →
      u ∈ (PoleChart.chosen bx L.j).source ∧ PoleChart.chosen bx L.j u ∈ L.D.U) ∧
    ∀ k ∈ L.D.active, AxisSlice L k (projection hi gx by' x)

/-- A common preconnected path to the divisor can be thickened to
the needed open overlap in the first integration chart. -/
theorem geometric_of_path {k : J} {x : X} {y : Y} {S : Set X}
    (hS : _root_.IsPreconnected S) (hx : x ∈ S) (hy : i.val.base y ∈ S)
    (hL : ∀ u ∈ S, u ∈ (PoleChart.chosen bx L.j).source ∧ PoleChart.chosen bx L.j u ∈ L.D.U)
    (hR : ∀ u ∈ S, u ∈ (PoleChart.chosen bx R.j).source ∧ PoleChart.chosen bx R.j u ∈ R.D.U)
    (hl : AxisSlice L k y) (hr : AxisSlice R k y) :
    GeometricWindow L R k x := by
  let c := PoleChart.chosen bx L.j
  let d := PoleChart.chosen bx R.j
  let g := c.symm.trans d
  let U := L.D.U ∩ (g.source ∩ g ⁻¹' R.D.U)
  have ho : IsOpen U := L.D.ho.inter (g.isOpen_inter_preimage R.D.ho)
  have ht : c '' S ⊆ U := by
    rintro _ ⟨u,hu,rfl⟩
    have hc : c.symm (c u) = u := c.left_inv (hL _ hu).1
    refine ⟨(hL _ hu).2,⟨c.map_source (hL _ hu).1,?_⟩,?_⟩
    · change c.symm (c u) ∈ d.source
      rw [hc]
      exact (hR _ hu).1
    · change d (c.symm (c u)) ∈ R.D.U
      rw [hc]
      exact (hR _ hu).2
  have hs : _root_.IsPreconnected (c '' S) :=
    hS.image c (c.continuousOn.mono fun u hu => (hL _ hu).1)
  let W := connectedComponentIn U (c x)
  have hw : W ⊆ U := connectedComponentIn_subset _ _
  have hm : c '' S ⊆ W := hs.subset_connectedComponentIn (mem_image_of_mem _ hx) ht
  exact ⟨W,ho.connectedComponentIn,isPreconnected_connectedComponentIn,hm (mem_image_of_mem _ hx),
    fun _ h => (hw h).1,fun _ h => (hw h).2.1,fun _ h => (hw h).2.2,
    y,(hL _ hy).1,hm (mem_image_of_mem _ hy),hl,hr⟩

theorem geometric_of_cylinders (hL : InCylinder L) (hR : InCylinder R) {k : J} {x : X}
    (hl : L.carrier k x) (hr : R.carrier k x) : GeometricWindow L R k x := by
  let := bx.charted
  let := bx.real ∞
  let := by'.charted
  obtain ⟨r,hr',hl'⟩ := hL
  obtain ⟨t,_,ht'⟩ := hR
  obtain ⟨hxr,hL',hls⟩ := hl' x hl.2.1 (L.D.sub hl.2.2)
  obtain ⟨hxt,hR',hrs⟩ := ht' x hr.2.1 (R.D.sub hr.2.2)
  obtain ⟨S,hS,hx,hy,hs⟩ := (metricTube hi gx by').inward (x := x) (hxr.trans_le hr')
  exact geometric_of_path L R hS hx hy
    (fun u hu => hL' u ((hs _ hu).1.trans_lt hxr) (hs _ hu).2)
    (fun u hu => hR' u ((hs _ hu).1.trans_lt hxt) (hs _ hu).2)
    (hls k hl.1) (hrs k hr.1)

end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.geometric_of_path
#print axioms KT3.SerreRestriction.StepTwo.geometric_of_cylinders
