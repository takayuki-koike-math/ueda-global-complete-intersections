import OrientedSpin
import MetricPanels

/-! # Finitely many positive normal frames with a common radius -/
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
variable (by' : A.Pure (q+1))
open ANNS.BoxFormStokes

structure NormalCover where
  count : ℕ
  point : Fin count → Y
  S : Fin count → Set Y
  V : Fin count → Angle (i := i) gx by'
  r : ℝ
  pos : 0 < r
  le : r ≤ bound hi gx by'
  covers : ∀ y, ∃ a, y ∈ S a
  oriented :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    ∀ a, (V a).Oriented bx.positiveAtlas (point a) (S a) r

namespace NormalCover

theorem nonempty : Nonempty (NormalCover hi gx by') := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  choose V S r hr using (fun p => orientedCharts hi gx by' p)
  let C := FiberRotation.FrameChoice.ofCompact S (fun p => (hr p).2.2.opened)
    (fun p => ⟨p,(hr p).2.2.mem⟩)
  obtain ⟨a,ha⟩ := C.covers (Classical.arbitrary Y)
  let A := (Finset.univ : Finset (Fin C.count))
  have hA : A.Nonempty := ⟨a,Finset.mem_univ _⟩
  let ρ := A.inf' hA (r ∘ C.chart)
  have hρ : 0 < ρ := (Finset.lt_inf'_iff hA).mpr fun k _ => (hr (C.chart k)).1
  have hle (k : Fin C.count) : ρ ≤ r (C.chart k) :=
    Finset.inf'_le (r ∘ C.chart) (Finset.mem_univ k)
  refine ⟨⟨C.count,C.chart,S ∘ C.chart,V ∘ C.chart,ρ,hρ,
    (hle a).trans (hr _).2.1,C.covers,?_⟩⟩
  intro k
  have h := (hr (C.chart k)).2.2
  exact ⟨h.opened,h.mem,h.sub,h.regular,
    fun y hy z hz => h.smooth y hy z (hz.trans_le (hle k)),
    fun w hw hn => h.positive w hw (hn.trans_le (hle k))⟩

def choose : NormalCover hi gx by' := Classical.choice (nonempty hi gx by')

variable {hi gx by'} (F : NormalCover hi gx by')

def selection : FiberRotation.FrameChoice F.S where
  count := F.count
  chart := id
  opened k := by
    let := by'.charted
    let := bx.charted
    let := bx.real ∞
    exact (F.oriented k).opened
  covers := F.covers

def U (y : Y) : Set Y := F.S (F.selection.index y)

theorem neighborhood (y : Y) : F.U y ∈ 𝓝 y :=
  (F.selection.opened _).mem_nhds (F.selection.mem y)

def frame : Angle (i := i) gx by' := by
  letI := by'.charted
  letI := bx.charted
  letI := bx.real ∞
  exact AngularFrame.joint F.selection F.V

end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.choose
#print axioms KT3.SerreRestriction.NormalCover.neighborhood
#print axioms KT3.SerreRestriction.NormalCover.frame
