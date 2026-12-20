import PanelOneForm
import PolarPoleGlue
import MovingEquation
import PatchFaceValue
import SmallSpherePatches

/-! # Holomorphic residue coordinates in the real integration atlas -/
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
    [CompactSpace X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes


open KT3.Normal MovingChart

open ANNS.ChapterIII ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
namespace PoleChart
open NormalCover ANNS.ChartTangentMaps
variable (Q R : ResidueStalks.Patch i bx by') (j k : chartIndex bx)
  {x : X} {z : H (q+1+1)}

def chosen (bx : AX.Pure (q+1+1)) (j : chartIndex bx) :
    OpenPartialHomeomorph X (H (q+1+1)) := by
  letI := bx.charted
  exact (centers bx).chart j

theorem chart_mem (bx : AX.Pure (q+1+1)) (j : chartIndex bx) :
    letI := bx.charted
    chosen bx j ∈ IsManifold.maximalAtlas 𝓘(ℝ,H (q+1+1)) ∞ X := by
  let := bx.charted
  let := bx.real ∞
  exact (centers bx).modelCover.chart_smooth j

def T := (chosen bx j).target ∩ (chosen bx j).symm ⁻¹' (Q.U : Set X)

def φ := bx.coord Q.q ∘ (chosen bx j).symm

theorem openT : IsOpen (T Q j) :=
  (chosen bx j).symm.isOpen_inter_preimage Q.U.isOpen

theorem memT (hx : x ∈ domain Q j) : chosen bx j x ∈ T Q j :=
  ⟨(chosen bx j).map_source hx.1,show (chosen bx j).symm (chosen bx j x) ∈ Q.U from
    Set.mem_of_eq_of_mem ((chosen bx j).left_inv hx.1) hx.2⟩

theorem smooth : ContDiffOn ℝ ∞ (φ Q j) (T Q j) := by
  let := bx.charted
  let := bx.real ∞
  exact (ANNS.SmoothChartLocalLp.transition_smooth (chosen bx j) (bx.coord Q.q)
    (chart_mem bx j) (IsManifold.subset_maximalAtlas ((bx.mem_atlas).mpr (bx.admitted Q.q)))).mono
      (fun _ h => ⟨h.1,Q.sourceX h.2⟩)

theorem derivative (hx : x ∈ domain Q j) :
    fderiv ℝ (φ Q j) (chosen bx j x) = (linear Q j x).toContinuousLinearMap := by
  let := bx.charted
  let := bx.real ∞
  rw [linear,dite_eq_left hx]
  exact changeEquiv_eq (chosen bx j) (bx.coord Q.q) (chart_mem bx j)
    (IsManifold.subset_maximalAtlas ((bx.mem_atlas).mpr (bx.admitted Q.q)))
    ((chosen bx j).map_source hx.1) (Q.sourceX (memT Q j hx).2)

theorem diff (hz : z ∈ T Q j) : DifferentiableAt ℝ (φ Q j) z :=
  ((smooth Q j).contDiffAt ((openT Q j).mem_nhds hz)).differentiableAt (by simp)

def τ (bx : AX.Pure (q+1+1)) (j k : chartIndex bx) := (chosen bx j).symm.trans (chosen bx k)

theorem diff_τ (bx : AX.Pure (q+1+1)) (j k : chartIndex bx) (hz : z ∈ (τ bx j k).source) :
    DifferentiableAt ℝ (τ bx j k) z := by
  let := bx.charted
  let := bx.real ∞
  exact ((ANNS.SmoothChartLocalLp.transition_smooth _ _ (chart_mem bx j) (chart_mem bx k)).contDiffAt
    ((τ bx j k).open_source.mem_nhds hz)).differentiableAt (by simp)

theorem change_germ (hz : z ∈ T Q j) (ht : z ∈ (τ bx j k).source) :
    φ R k ∘ τ bx j k =ᶠ[𝓝 z] ((bx.coord R.q) ∘ (bx.coord Q.q).symm) ∘ φ Q j := by
  filter_upwards [(openT Q j).mem_nhds hz,(τ bx j k).open_source.mem_nhds ht] with z' h₁ h₂
  have hx : (chosen bx k).symm (τ bx j k z') = (chosen bx j).symm z' :=
    (chosen bx k).left_inv h₂.2
  simp only [φ, Function.comp_apply, hx, (bx.coord Q.q).left_inv (Q.sourceX h₁.2)]

def denom := Atlas.extend (eqn Q.a) ∘ (chosen bx j).symm

theorem denom_smooth : ContDiffOn ℝ ∞ (denom Q j) (T Q j) := by
  intro z hz
  have hd : AnalyticAt ℂ (Atlas.extend (eqn Q.a) ∘ (bx.coord Q.q).symm) (φ Q j z) :=
    (Atlas.good_iff (bx.admitted Q.q) (Q.sourceX hz.2)).mp
      (Atlas.extend_good (eqn Q.a) hz.2)
  apply ContDiffAt.contDiffWithinAt
  refine ((hd.contDiffAt.restrict_scalars ℝ).comp z
    ((smooth Q j).contDiffAt ((openT Q j).mem_nhds hz))).congr_of_eventuallyEq ?_
  filter_upwards [(openT Q j).mem_nhds hz] with w hw
  exact congrArg (Atlas.extend (eqn Q.a)) ((bx.coord Q.q).left_inv (Q.sourceX hw.2)).symm

end PoleChart
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.PoleChart.chart_mem
#print axioms KT3.SerreRestriction.PoleChart.openT
#print axioms KT3.SerreRestriction.PoleChart.memT
#print axioms KT3.SerreRestriction.PoleChart.smooth
#print axioms KT3.SerreRestriction.PoleChart.derivative
#print axioms KT3.SerreRestriction.PoleChart.diff
#print axioms KT3.SerreRestriction.PoleChart.diff_τ
#print axioms KT3.SerreRestriction.PoleChart.change_germ
#print axioms KT3.SerreRestriction.PoleChart.denom_smooth
