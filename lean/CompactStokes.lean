import BoundaryLimit
import BulkLimit
import PanelLaurentSequence

/-! # Convergence of both currents and the Stokes contradiction -/
namespace KT3.FixedTube
open Filter Topology ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] {b : ℕ → H}
    (S : FixedTube H b)

/-- Only relative C⁰ convergence of the two varying forms is needed. -/
def Coefficients : Prop :=
  OnCompact S.F.C S.F.D.boundary (fun i => scalarForm S.F.C (S.a i).val) (scalarForm S.F.C S.ξ.val) ∧
    OnCompact S.F.C S.F.Ω (fun i => scalarForm S.F.C (S.s i).val) 0

theorem converges_of_coefficients [CompactSpace S.F.M] (h : S.Coefficients) : S.Converges :=
  ⟨S.boundary_limit h.1,S.bulk_limit h.2⟩

end KT3.FixedTube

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
set_option maxHeartbeats 900000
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
variable [SecondCountableTopology X] [T2Space Y]

variable [MeasurableSpace Y] [BorelSpace Y]
    {V : Submodule ℂ (Space gy)} {η : ℕ → Space gy} (L : OrthogonalLimit V η)
    (f : ℕ → PoleForm hi bx by') (a : PoleForm hi bx by') (hy : gy.Kahler)
    (θ : dualCycle by') (hθ : trace hi a = θ.val)

def ChartLimits : Prop :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ht : 0 < t, ∀ hr : t < P.radius,
    ∃ D : P.Sequence ht hr (L.b ∘ L.φ) f, (D.tube a).toRegularized.toChart.toFixed.Coefficients


include hθ in
theorem tubeData_of_limits [SecondCountableTopology Y]
    (h : P.ChartLimits L f a) :
    Nonempty (TubeData (Space gy →L[ℝ] ℂ) (Space gy →L[ℝ] ℂ) L
      (testFirst gy (antiCycle gy hy (holomorphic gy L.v)) θ)) := by
  let := bx.charted
  let := bx.real ∞
  let := KahlerOne.finite gy
  let α := Projected.mixedTest hi gx gy L.v
  have hv := P.projected_mixed L.v
  have hz : ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∃ S : FixedTube (Space gy) (L.b ∘ L.φ), S.Converges ∧ S.value L.v = P.interiorValue a α t := by
    filter_upwards [h,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds P.pos)] with t h ht hr
    obtain ⟨D,hD⟩ := h ht hr
    let S := (D.tube a).toRegularized.toChart.toFixed
    let : CompactSpace S.F.M := (inferInstance : CompactSpace X)
    refine ⟨S,S.converges_of_coefficients hD,?_⟩
    rw [interiorValue,dite_eq_left (show 0 < t ∧ t < P.radius from ⟨ht,hr⟩)]
    exact P.value_inner_of_read ht hr S rfl L.v a α (Projected.mixedTest_eq hi gx gy L.v)
  obtain ⟨_,S,hS,_⟩ := hz.exists
  refine ⟨S.toTubeStokes hS,P.interiorValue a α,0,rfl,?_,?_⟩
  · rw [L.boundary_zero]
    filter_upwards [hz] with t h
    obtain ⟨R,hR,he⟩ := h
    exact he.symm.trans ((R.eval_eq hR L.v).symm.trans (L.boundary_zero (R.toTubeStokes hR)))
  · rw [sub_zero]
    exact P.interiorValue_mixed α a (holomorphic gy L.v) hv hy θ hθ

end Panels
end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.FixedTube.converges_of_coefficients
#print axioms KT3.SerreRestriction.NormalCover.Panels.tubeData_of_limits
