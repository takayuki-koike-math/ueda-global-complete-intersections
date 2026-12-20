import PanelStepThree
import ParallelRealization

/-! # Stokes data from the regularized sequence on the inner domains -/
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
variable [SecondCountableTopology X] [T2Space Y] [SecondCountableTopology Y]
    {E : Type} [TopologicalSpace E] (u : ℕ → E) (σ : E)
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {V : Submodule ℂ G} {η : ℕ → G} (L : OrthogonalLimit V η)
    (a : PoleForm hi bx by') (v : HolOne by')

/-- The Step 2 input is on actual inner domains. A single smooth test
extends the projected covector at zero, and reads the regularized
one-form on the shrinking tubes. No boundary integral is prescribed. -/
def StepTwo : Prop :=
  letI := bx.charted
  letI := bx.real ∞
  ∃ α : Test bx, P.ProjectedAtZero α v ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ht : 0 < t, ∀ hr : t < P.radius,
      ∃ (T : ParallelTube G (L.b ∘ L.φ)) (h : T.F = P.innerTube ht hr),
        let S := T.toRegularized.toChart.toFixed
        let R := S.withXi h (PoleChart.extension hi gx a ht)
        scalarForm (centers bx) α = S.readAlpha h L.v ∧
          Nonempty (CoefficientModel E u σ G R.boundary R.bulk R.value)

variable [FiniteDimensional ℂ G] (hu : Tendsto u atTop (𝓝 σ)) (hy : gy.Kahler)
    (θ : dualCycle by') (hθ : trace hi a = θ.val)

include hu hθ in
theorem tubeData (h : P.StepTwo u σ L a v) :
    Nonempty (TubeData (G →L[ℝ] ℂ) (G →L[ℝ] ℂ) L (testFirst gy (antiCycle gy hy v) θ)) := by
  obtain ⟨α,hv,hT⟩ := h
  have hz : ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∃ S : FixedTube G (L.b ∘ L.φ), S.Converges ∧ S.value L.v = P.interiorValue a α t := by
    filter_upwards [hT,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds P.pos)] with t h ht hr
    obtain ⟨T,e,he,⟨M⟩⟩ := h ht hr
    let S := T.toRegularized.toChart.toFixed
    refine ⟨S.withXi e (PoleChart.extension hi gx a ht),(M.toData hu).limits,?_⟩
    rw [interiorValue,dite_eq_left (show 0 < t ∧ t < P.radius from ⟨ht,hr⟩)]
    exact P.value_inner_of_read ht hr S e L.v a α he
  obtain ⟨_,S,hS,_⟩ := hz.exists
  refine ⟨S.toTubeStokes hS,P.interiorValue a α,0,rfl,?_,?_⟩
  · rw [L.boundary_zero]
    filter_upwards [hz] with t h
    obtain ⟨R,hR,he⟩ := h
    exact he.symm.trans ((R.eval_eq hR L.v).symm.trans (L.boundary_zero (R.toTubeStokes hR)))
  · rw [sub_zero]
    exact P.interiorValue_mixed α a v hv hy θ hθ

end Panels
end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.NormalCover.Panels.tubeData
