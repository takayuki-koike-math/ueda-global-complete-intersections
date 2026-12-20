import PanelEvaluation

/-! # A finite compact cover for the normal-disk readings -/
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

namespace NormalCover
variable {hi gx} (F : NormalCover hi gx by') (k : Fin F.count)

open Set ANNS.FiberRotation
variable (gy : Fundamental.Metric by')

structure Panel (F : NormalCover hi gx by') (gy : Fundamental.Metric by') where
  a : Fin F.count
  Q : ResidueStalks.Patch i bx by'
  j : chartIndex bx
  K : Set Y
  compact : IsCompact K
  r : ℝ
  pos : 0 < r
  D : MovingChart.Field Q j K r
  onPanel : F.OnPanel a Q j (fun y : K => y.val) gy D

theorem panel_at [SecondCountableTopology X] (y : Y) : ∃ B : Panel F gy, y ∈ interior B.K := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  have he : Topology.IsEmbedding (fun z : Y => (show X from i.val.base z)) := hi.closed.toIsEmbedding
  let : T2Space Y := he.t2Space
  obtain ⟨a,ha⟩ := F.covers y
  obtain ⟨Q,hQ⟩ := ResidueStalks.Patch.exists_at hi bx by' (i.val.base y)
  obtain ⟨j,hj⟩ := (centers bx).modelCover.covers (show X from i.val.base y)
  let U := F.S a ∩ (fun z : Y => (show X from i.val.base z)) ⁻¹' (domain (X := X) Q j : Set X)
  have ho : IsOpen U := (F.oriented a).opened.inter
    ((((centers bx).chart j).open_source.inter Q.U.isOpen).preimage he.continuous)
  have hy : y ∈ U := ⟨ha,hj,hQ⟩
  obtain ⟨K,hK,hm,hs⟩ := exists_compact_between isCompact_singleton ho (singleton_subset_iff.mpr hy)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨r,hr,D,hD⟩ := F.normalized_field a Q j (fun z : K => z.val) gy
    continuous_subtypeVal (fun z => (hs z.property).1) (fun z => (hs z.property).2)
  exact ⟨⟨a,Q,j,K,hK,r,hr,D,hD⟩,hm rfl⟩

/-- Disjoint measurable pieces select a member of a *compact* family of
readings, so that all estimates persist up to each piece's closure. -/
structure Panels (F : NormalCover hi gx by') (gy : Fundamental.Metric by') where
  B : Y → Panel F gy
  C : FrameChoice (fun y => interior (B y).K)
  radius : ℝ
  pos : 0 < radius
  le : ∀ j, radius ≤ (B (C.chart j)).r

theorem panels_nonempty [SecondCountableTopology X] : Nonempty (Panels F gy) := by
  choose B hB using F.panel_at gy
  let C := FrameChoice.ofCompact (fun y => interior (B y).K) (fun _ => isOpen_interior)
    (fun y => ⟨y,hB y⟩)
  obtain ⟨a,_⟩ := C.covers (Classical.arbitrary Y)
  let S := (Finset.univ : Finset (Fin C.count))
  have hS : S.Nonempty := ⟨a,Finset.mem_univ _⟩
  let r := fun j => (B (C.chart j)).r
  exact ⟨⟨B,C,S.inf' hS r,(Finset.lt_inf'_iff hS).mpr (fun _ _ => (B _).pos),
    fun j => Finset.inf'_le r (Finset.mem_univ j)⟩⟩

def panels [SecondCountableTopology X] : Panels F gy := Classical.choice (F.panels_nonempty gy)

namespace Panels
variable {F gy} (P : Panels F gy)

def panel (l : Fin P.C.count) := P.B (P.C.chart l)

theorem subset (l : Fin P.C.count) : P.C.piece l ⊆ (P.panel l).K := by
  intro y hy
  have h : y ∈ interior (P.B (P.C.chart (P.C.first y))).K := P.C.mem y
  rw [show P.C.first y = l from hy] at h
  exact interior_subset h

theorem partition [MeasurableSpace Y] [OpensMeasurableSpace Y] :
    (∀ l, MeasurableSet (P.C.piece l)) ∧
    Pairwise (fun a b => Disjoint (P.C.piece a) (P.C.piece b)) ∧
    (⋃ l, P.C.piece l) = univ :=
  ⟨P.C.measurable_piece,P.C.disjoint,P.C.union_pieces⟩

end Panels
end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.NormalCover.panel_at
#print axioms KT3.SerreRestriction.NormalCover.panels
#print axioms KT3.SerreRestriction.NormalCover.Panels.subset
#print axioms KT3.SerreRestriction.NormalCover.Panels.partition
