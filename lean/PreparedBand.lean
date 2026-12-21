import LaurentGerm

/-! # Fixing one weighted chart for every member of the deformation family -/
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
variable [T2Space Y] {J Q : Type} {O : J → Opens Y} {F : LaurentFamily A O Q}

namespace StepTwo

variable [Fintype J] [SecondCountableTopology X]
    {hi gx} {gy : Fundamental.Metric by'} {V : Submodule ℂ (Space gy)}
    (lift : V →ₗ[ℂ] HolOne bx) (E : Equations bx by' i F) (p : Y)

variable (hi gx gy)
structure Prepared where
  C : Germ bx by' i F p (E.active (hi := hi) p) E.base E.w
  A₀ : Set (H (q+1+1))
  B : Band hi gx by' O (E.active (hi := hi) p) p C.j₀ A₀
  sub : B.domain ⊆ C.U
  target : B.domain ⊆ PoleChart.T C.R C.j₀
  fixed : letI := bx.charted
          let P := E.partition (hi := hi)
          ∀ z ∈ B.domain, let x := (PoleChart.chosen bx C.j₀).symm z
          (∀ l ∈ P.active (i.val.base p), x ∈ E.W l) ∧
            (∀ l ∉ P.active (i.val.base p), P.χ l x = 0) ∧
            ∑ l ∈ P.active (i.val.base p), P.χ l x = 1
  frame : letI := bx.charted
          let c := PoleChart.chosen bx C.j₀
          ∀ v : Space gy, ∀ u : V,
            TubeFrame B.domain (coordinate c (Projected.connection hi gx gy v))
              (-(coordinate c (mixed bx (lift u))))


omit [SecondCountableTopology X] in
theorem prepare (hx : gx.Kahler) (hy : gy.Kahler) :
    Nonempty (Prepared hi gx gy lift E p) := by
  let := bx.charted
  let := by'.charted
  let := bx.real ∞
  let C := E.chart hi p
  let x : X := i.val.base p
  let c := PoleChart.chosen bx C.j₀
  let P := E.partition (hi := hi)
  have hz : radius hi gx by' x ≤ bound hi gx by' / 2 :=
    (metricTube hi gx by').radius_image p |>.trans_le (half_pos (metricTube hi gx by').pos).le
  obtain ⟨r,hr,_,⟨F₀⟩⟩ := Projected.parallel_family hi gx gy hx hy
    (lift.restrictScalars ℝ) C.j₀ hz C.mem.1
  have hc : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    simpa only [c.left_inv C.mem.1] using (c.continuousAt_symm (c.map_source C.mem.1)).tendsto
  have hf := hc.eventually (P.fixed E.op (show x ∈ range (i.val.base : Y → X) from ⟨p,rfl⟩))
  have ht := (PoleChart.openT C.R C.j₀).mem_nhds (PoleChart.memT C.R C.j₀ C.mem)
  have ho : ∀ l ∈ E.active (hi := hi) p, p ∈ O l :=
    fun l hl => E.trace l p (E.active_mem p hl)
  obtain ⟨B⟩ := make_band hi gx O by' _ p C.j₀ C.mem.1 ho
    (inter_mem C.nbhd (inter_mem ht (inter_mem (Metric.ball_mem_nhds (c x) hr) hf)))
  exact ⟨⟨C,_,B,fun _ he => (B.inside he).1,fun _ he => (B.inside he).2.1,
    fun _ he => (B.inside he).2.2.2,fun v u => (F₀.T v u).restrict
      (fun _ he => (B.inside he).2.2.1)⟩⟩

end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.prepare
