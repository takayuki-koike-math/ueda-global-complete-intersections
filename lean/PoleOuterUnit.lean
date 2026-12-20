import PoleOuterDerivative
import HermitianUnitFrame

/-! # Unit Hermitian frames in an arbitrary real integration chart -/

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
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}}
    [SecondCountableTopology X] [CompactSpace X] [T2Space X]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
open ANNS LaurentFamily KT3.Normal MovingChart Set Function

open ANNS.ChapterIII ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
namespace PoleChart
open NormalCover
variable (Q : ResidueStalks.Patch i bx by') (j : chartIndex bx)
    {x : X} (hx : x ∈ domain Q j)

omit [SecondCountableTopology X] [T2Space X] in
include hx in
theorem coord_linear (p : X) (hp : x ∈ (bx.coord p).source) :
    let d := bx.coord p
    let c := chosen bx j
    fderiv ℝ (bx.coord Q.q ∘ d.symm) (d x) =
      (linear Q j x).toContinuousLinearMap.comp (fderiv ℝ (c ∘ d.symm) (d x)) := by
  let := bx.charted
  let := bx.real ∞
  intro d c
  let b := bx.coord Q.q
  have hc : x ∈ c.source := hx.1
  have hz : d x ∈ (d.symm.trans c).source :=
    ⟨d.map_source hp,show d.symm (d x) ∈ c.source from Set.mem_of_eq_of_mem (d.left_inv hp) hc⟩
  have ha : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,H (q+1+1)) ∞ X :=
    IsManifold.subset_maximalAtlas ((bx.mem_atlas).mpr (bx.admitted p))
  have ht : DifferentiableAt ℝ (c ∘ d.symm) (d x) :=
    ((ANNS.SmoothChartLocalLp.transition_smooth d c ha (chart_mem bx j)).contDiffAt
      ((d.symm.trans c).open_source.mem_nhds hz)).differentiableAt (by simp)
  have eq : (c ∘ d.symm) (d x) = chosen bx j x := congrArg c (d.left_inv hp)
  have hφ : DifferentiableAt ℝ (φ Q j) ((c ∘ d.symm) (d x)) := by
    rw [eq]
    exact diff Q j (memT Q j hx)
  have he : b ∘ d.symm =ᶠ[𝓝 (d x)] (φ Q j) ∘ c ∘ d.symm := by
    filter_upwards [(d.symm.trans c).open_source.mem_nhds hz] with z h
    exact congrArg b (c.left_inv h.2).symm
  rw [he.fderiv_eq,fderiv_comp (d x) hφ ht,eq,derivative Q j hx]

/-- The Jacobian of a patch can be evaluated in the actual integration
chart by transporting a unit-volume frame from any holomorphic chart. -/
theorem unit_jac (p : X) (hp : x ∈ (bx.coord p).source)
    (α : Step2Flat.Form (H (q+1+1)) (2*(q+1+1))) :
    let d := bx.coord p
    let c := chosen bx j
    α (fderiv ℝ (c ∘ d.symm) (d x) ∘ HodgeVolume.unitFrame gx p x) =
      (active hi Q j hx).jac gx α := by
  intro d c
  let D := active hi Q j hx
  let L := linear Q j x
  let β := α.compContinuousLinearMap L.symm.toContinuousLinearMap
  have h := HodgeVolume.unitFrame_change gx hp (Q.sourceX hx.2) β
  rw [coord_linear Q j hx p hp] at h
  have hl : α (fderiv ℝ (c ∘ d.symm) (d x) ∘ HodgeVolume.unitFrame gx p x) =
      β (L.toContinuousLinearMap.comp (fderiv ℝ (c ∘ d.symm) (d x)) ∘ HodgeVolume.unitFrame gx p x) := by
    apply congrArg α
    funext l
    exact (L.symm_apply_apply _).symm
  refine (hl.trans h).trans ?_
  rw [← D.normalized_apply]
  apply congrArg α
  funext l
  change Fin (2*(q+1)+1+1) at l
  cases l using Fin.cases with
  | zero =>
    change L.symm ((HodgeVolume.factor gx (bx.coord Q.q) (bx.coord Q.q x))⁻¹ •
      HodgeVolume.pairedBase (q+1) 0) = _
    rw [map_smul,HodgeVolume.pairedBase_apply]
    rfl
  | succ k =>
    change L.symm (HodgeVolume.pairedBase (q+1) k.succ) = _
    rw [HodgeVolume.pairedBase_apply]
    rfl

variable [CompactSpace Y] [ConnectedSpace Y] (a : PoleForm hi bx by') (u : HolOne bx)
    {s : ℝ} (hs : 0 < s)

/-- A coordinate expression for the bulk integrand that does not depend
on a choice of a local defining equation. -/
theorem outer_unit (j : chartIndex bx) (hc : x ∈ (chosen bx j).source)
    (p : X) (hp : x ∈ (bx.coord p).source) (hρ : s ≤ radius hi gx by' x)
    (hg : gx.Kahler) (w : dualCycle bx)
    (hw : (residueComplex hi bx by').incl.onOpen (q+1) ⊤ w.val =
      SerreRestriction.derivative hi bx by' a) :
    letI := bx.charted
    letI := bx.real ∞
    let C := centers bx
    let d := bx.coord p
    let c := C.chart j
    coordinate c (scalarForm C (testDCLM C (CompactExhaustion.choice X)
      (outer hi gx a u hs)).val) (c x)
      (fderiv ℝ (c ∘ d.symm) (d x) ∘ HodgeVolume.unitFrame gx p x) =
        Serre.Excision.density (E := line AX) gx (antiCycle gx hg u).val w.val x := by
  let := bx.charted
  let := bx.real ∞
  intro C d c
  obtain ⟨R,hR⟩ := ResidueStalks.Patch.exists_at hi bx by' x
  have hm : x ∈ domain R j := ⟨hc,hR⟩
  exact (unit_jac hi gx R j hm p hp _).trans (outer_density hi gx a u hs R j hm hρ hg w hw)

end PoleChart
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.PoleChart.coord_linear
#print axioms KT3.SerreRestriction.PoleChart.unit_jac
#print axioms KT3.SerreRestriction.PoleChart.outer_unit