import CoverRotation
import LinearOriented

/-! # A finite oriented normal cover with rotational transition functions -/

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

theorem linearOrientedCharts (p : Y) :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    ∃ (V : Angle (i := i) gx by') (S : Set Y) (r : ℝ),
      0 < r ∧ r ≤ bound hi gx by' ∧ V.IsLinear ∧ V.Oriented bx.positiveAtlas p S r := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let := by'.real ∞
  let T := metricTube hi gx by'
  have hd : Module.finrank ℝ (H (q+1+1)) = Module.finrank ℝ (H (q+1)) + 2 := by
    rw [Atlas.Pure.paired_dim,Atlas.Pure.paired_dim]
    omega
  exact T.linear_oriented_exponential bx.positiveAtlas p ((embedded hi).real by' bx) hd

namespace NormalCover

theorem exists_rotations :
    ∃ F : NormalCover hi gx by', F.LinearFrames ∧ F.Rotations := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  choose V S r hr using (fun p => linearOrientedCharts hi gx by' p)
  let C := FiberRotation.FrameChoice.ofCompact S (fun p => (hr p).2.2.2.opened)
    (fun p => ⟨p,(hr p).2.2.2.mem⟩)
  obtain ⟨a,ha⟩ := C.covers (Classical.arbitrary Y)
  let A := (Finset.univ : Finset (Fin C.count))
  have hA : A.Nonempty := ⟨a,Finset.mem_univ _⟩
  let ρ := A.inf' hA (r ∘ C.chart)
  have hρ : 0 < ρ := (Finset.lt_inf'_iff hA).mpr fun k _ => (hr (C.chart k)).1
  have hle (k : Fin C.count) : ρ ≤ r (C.chart k) :=
    Finset.inf'_le (r ∘ C.chart) (Finset.mem_univ k)
  let F : NormalCover hi gx by' := ⟨C.count,C.chart,S ∘ C.chart,V ∘ C.chart,ρ,hρ,
    (hle a).trans (hr _).2.1,C.covers,by
    intro k
    have h := (hr (C.chart k)).2.2.2
    exact ⟨h.opened,h.mem,h.sub,h.regular,
      fun y hy z hz => h.smooth y hy z (hz.trans_le (hle k)),
      fun w hw hn => h.positive w hw (hn.trans_le (hle k))⟩⟩
  have hlin : F.LinearFrames := fun k => (hr (C.chart k)).2.2.1
  exact ⟨F,hlin,F.rotations hlin⟩

def linearCover : NormalCover hi gx by' := Classical.choose (exists_rotations hi gx by')

theorem linearCover_linear : (linearCover hi gx by').LinearFrames :=
  (Classical.choose_spec (exists_rotations hi gx by')).1

theorem linearCover_rotations : (linearCover hi gx by').Rotations :=
  (Classical.choose_spec (exists_rotations hi gx by')).2

end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.linearOrientedCharts
#print axioms KT3.SerreRestriction.NormalCover.exists_rotations
#print axioms KT3.SerreRestriction.NormalCover.linearCover_linear
#print axioms KT3.SerreRestriction.NormalCover.linearCover_rotations
