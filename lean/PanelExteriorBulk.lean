import BulkDensity
import LevelBulk
import LevelBulkFrame
import PoleOuterUnit
import PanelStokesLimit

/-! # The bulk term for the complement of the metric tube -/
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
variable {hi gx} (F : NormalCover hi gx by')

open Set ANNS.FiberRotation
variable (gy : Fundamental.Metric by')


open MeasureTheory
namespace Panels
variable {F gy} (P : Panels F gy)
open KT3.SerreTube.Face ANNS.ChapterIII
variable {s : ℝ}


open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite


open LaurentFamily.Transverse
variable [SecondCountableTopology X] (a : PoleForm hi bx by') (u : HolOne bx)
    (hs : 0 < s) (hr : s < P.radius) (hx : gx.Kahler) (w : dualCycle bx)
    (hw : (residueComplex hi bx by').incl.onOpen (q+1) ⊤ w.val =
      SerreRestriction.derivative hi bx by' a)

include hw in
theorem outer_bulk :
    let D := P.outerTube hs hr
    D.D.current D.C D.K (testDCLM D.C D.K (PoleChart.outer hi gx a u hs)) =
      Serre.Excision.away (E := line AX) gx (antiCycle gx hx u).val w.val
        (outside (SerreRestriction.radius hi gx by') s) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  intro D
  let C := centers bx
  let T := metricTube hi gx by'
  let hbound := hr.trans_le P.bound_le
  let B := fun p => T.localChart P.patchU P.patchU_mem hbound p
    (T.outerChart bx.positiveAtlas (Atlas.Pure.paired_dim _) hs hbound p)
  let j := fun x => Classical.choose (C.modelCover.covers x)
  have hj (x : X) : x ∈ (C.chart (j x)).source := Classical.choose_spec (C.modelCover.covers x)
  let z := fun x => C.chart (j x) x
  let v := fun (p x : X) =>
    fderiv ℝ (C.chart (j x) ∘ (bx.coord p).symm) (bx.coord p x) ∘
      HodgeVolume.unitFrame gx p x
  let δ := Serre.Excision.density (E := line AX) gx (antiCycle gx hx u).val w.val
  let f := testDCLM C (CompactExhaustion.choice X) (PoleChart.outer hi gx a u hs)
  have ht (p : X) : Nonempty
      (Bulk.Transport C (D.D.patch p) (HodgeVolume.dV gx) j z (v p)) := by
    refine ⟨Bulk.Transport.of_level gx C j z (v p) (T.radius_continuous.sub continuous_const)
      (B p) (Bulk.paired_preserving _) ?_⟩
    intro c Φ L
    filter_upwards with x hm
    exact ⟨hj x,rfl,Bulk.level_frame gx (B p) (C.chart (j x))
      (C.modelCover.chart_smooth (j x)) hm.2 (hj x)⟩
  have he : outside (SerreRestriction.radius hi gx by') s =
      {x | 0 ≤ SerreRestriction.radius hi gx by' x - s} := by
    ext x
    simp only [outside,Set.mem_ofPred_eq,sub_nonneg]
  rw [he]
  refine (Bulk.current_density C D.D (CompactExhaustion.choice X) (HodgeVolume.dV gx) j z
    f δ v (fun p => Classical.choice (ht p)) ?_).2
  intro p x h hp
  exact PoleChart.outer_unit hi gx a u hs (j x) (hj x) p ((B p).sub hp)
    (sub_nonneg.mp h) hx w hw

include hw hs hr in
theorem exteriorValue_away :
    P.exteriorValue a u s =
      Serre.Excision.away (E := line AX) gx (antiCycle gx hx u).val w.val
        (outside (SerreRestriction.radius hi gx by') s) := by
  let D := P.outerTube hs hr
  rw [exteriorValue,dite_eq_left (show 0 < s ∧ s < P.radius from ⟨hs,hr⟩)]
  exact (D.D.stokes D.C D.K _).symm.trans (P.outer_bulk a u hs hr hx w hw)

end Panels
end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.Panels.outer_bulk
#print axioms KT3.SerreRestriction.NormalCover.Panels.exteriorValue_away
