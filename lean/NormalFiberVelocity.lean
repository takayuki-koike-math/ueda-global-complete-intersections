import DiskInverse
import ANNS.ChapterI.NativeExponentialDerivative

/-! # Initial velocity of the metric normal exponential at a fixed base point -/

namespace ANNS.NormalTube
open Bundle NormalGeometry Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 770000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 65536

variable {F E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y M : Type} [TopologicalSpace Y] [ChartedSpace F Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : NativeMetric E M} {i : Y → M} [FiniteDimensional ℝ E]

local notation "JY" => 𝓘(ℝ,F)
local notation "JM" => 𝓘(ℝ,E)
local notation "JT" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E)
local notation "JD" => ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,ℂ)




local notation "TM" => TangentBundle 𝓘(ℝ,E) M

namespace AngularFrame
variable (V : AngularFrame g F i) (y : Y)

/-- Fiber coordinates in the preferred chart at the foot point. -/
def fiberVector (z : ℂ) : E := (V.e (y,z)).val.2.snd

/-- The normal frame need only preserve lengths. The initial velocity
is defined from its differential, allowing nonlinear angular choices. -/
def velocity : ℂ →L[ℝ] E := fderiv ℝ (V.fiberVector y) 0

omit [FiniteDimensional ℝ E] in
theorem fiberVector_pair (z : ℂ) :
    (V.e (y,z)).val.2 = (⟨i y,V.fiberVector y z⟩ : TM) := by
  have h : (V.e (y,z)).val.2.proj = i y :=
    (V.e (y,z)).property.1.trans (congrArg i (V.base (y,z)))
  change (V.e (y,z)).val.2 = (⟨i y,(V.e (y,z)).val.2.snd⟩ : TM)
  rw [← h]

omit [FiniteDimensional ℝ E] in
theorem fiberVector_mem (z : ℂ) : V.fiberVector y z ∈ perpendicular g F i y := by
  apply (mem_perpendicular g y _).mpr
  have h := (V.e (y,z)).property.2
  rw [V.base] at h
  exact h

omit [FiniteDimensional ℝ E] in
theorem fiberVector_norm (z : ℂ) :
    Real.sqrt (g.inner (i y) (V.fiberVector y z) (V.fiberVector y z)) = ‖z‖ := by
  have h := V.length (y,z)
  rw [normalLength,V.fiberVector_pair] at h
  exact h

omit [FiniteDimensional ℝ E] in
theorem fiberVector_zero : V.fiberVector y 0 = 0 := by
  have h : normalLength g (V.e (y,0)) = 0 := (V.length _).trans norm_zero
  have hv := normalLength_zero h
  rw [fiberVector,hv]
  rfl

omit [FiniteDimensional ℝ E] in
theorem fiberVector_continuousAt (h : ContinuousAt V.e (y,0)) :
    ContinuousAt (V.fiberVector y) 0 := by
  let a := zeroVector (E := E) (i y)
  have hc : ContinuousAt (chartPair a) a :=
    (chartAt (ModelProd E E) a).continuousAt (mem_chart_source _ _)
  have h₁ : ContinuousAt (fun z : ℂ => (V.e (y,z)).val.2) 0 :=
    (show Continuous (fun w : normalSet g F i => w.val.2) from continuous_subtypeVal.snd).continuousAt.comp
      (f := fun z : ℂ => V.e (y,z))
      (h.comp (f := fun z : ℂ => (y,z)) (continuousAt_const.prodMk_nhds continuousAt_id))
  have h₂ : ContinuousAt (chartPair a) (V.e (y,0)).val.2 := by
    rw [V.fiberVector_pair,V.fiberVector_zero]
    exact hc
  have he : V.fiberVector y = fun z => (chartPair a (V.e (y,z)).val.2).2 := by
    funext z
    rw [V.fiberVector_pair]
    exact (congrArg Prod.snd (vector_chart (i y) (V.fiberVector y z))).symm
  rw [he]
  exact (h₂.comp (f := fun z : ℂ => (V.e (y,z)).val.2) h₁).snd

variable [T2Space M]
    (hc : ContinuousAt V.e (y,0))
    (hs : ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,ℂ)) 𝓘(ℝ,E) ∞ V.exponentialMap (y,0))

include hc in
theorem exp_germ :
    (fun z => V.exponentialMap (y,z)) =ᶠ[𝓝 (0:ℂ)] expChart g (i y) ∘ V.fiberVector y := by
  have hm : V.fiberVector y 0 ∈ (expChart g (i y)).source := by
    rw [V.fiberVector_zero]
    exact zero_mem g (i y)
  filter_upwards [(V.fiberVector_continuousAt y hc).eventually
    ((expChart g (i y)).open_source.eventually_mem hm)] with z hz
  change exponential g (V.e (y,z)).val.2 = _
  rw [V.fiberVector_pair]
  exact exp_vertical g (i y) hz

include hc hs in
theorem fiberVector_hasFDerivAt :
    HasFDerivAt (V.fiberVector y) (V.velocity y) 0 := by
  have h₁ : ContMDiffAt 𝓘(ℝ,ℂ) JM ∞ (fun z => V.exponentialMap (y,z)) 0 :=
    hs.comp 0 (f := fun z => (y,z)) (contMDiffAt_const.prodMk contMDiffAt_id)
  have hm : V.exponentialMap (y,0) ∈ (expChart g (i y)).target := by
    rw [V.exponentialMap_zero]
    exact center_mem g (i y)
  have h₂ := (exp_inverse_smooth g (i y)).contMDiffAt ((expChart g (i y)).open_target.mem_nhds hm)
  have hf := contMDiffAt_iff_contDiffAt.mp
    (h₂.comp 0 (f := fun z => V.exponentialMap (y,z)) h₁)
  apply DifferentiableAt.hasFDerivAt
  refine (hf.differentiableAt (by simp)).congr_of_eventuallyEq ?_
  have hv : V.fiberVector y 0 ∈ (expChart g (i y)).source := by
    rw [V.fiberVector_zero]
    exact zero_mem g (i y)
  filter_upwards [V.exp_germ y hc,(V.fiberVector_continuousAt y hc).eventually
    ((expChart g (i y)).open_source.eventually_mem hv)] with z hz h
  rw [comp_apply,hz]
  exact ((expChart g (i y)).left_inv h).symm

include hc hs in
theorem velocity_hasFDerivAt :
    HasFDerivAt (fun z => chartAt E (i y) (V.exponentialMap (y,z))) (V.velocity y) 0 := by
  let := FiniteDimensional.completeSpace ℝ E
  let N := normal g (i y)
  have hd : HasFDerivAt N.coord (ContinuousLinearMap.id ℝ E) (V.fiberVector y 0) := by
    rw [V.fiberVector_zero,← N.derivative]
    exact ((N.smooth.contDiffAt (N.coord.open_source.mem_nhds N.origin)).differentiableAt
      (by simp)).hasFDerivAt
  have h : HasFDerivAt (N.coord ∘ V.fiberVector y) (V.velocity y) 0 :=
    hd.comp 0 (V.fiberVector_hasFDerivAt y hc hs)
  apply h.congr_of_eventuallyEq
  have hm : V.fiberVector y 0 ∈ N.coord.source := by
    rw [V.fiberVector_zero]
    exact N.origin
  filter_upwards [V.exp_germ y hc,(V.fiberVector_continuousAt y hc).eventually
    (N.coord.open_source.eventually_mem hm)] with z hz hv
  rw [hz]
  exact (chartAt E (i y)).right_inv (N.subset (N.coord.map_source hv))

end AngularFrame
end
end ANNS.NormalTube

#print axioms ANNS.NormalTube.AngularFrame.fiberVector_mem
#print axioms ANNS.NormalTube.AngularFrame.fiberVector_norm
#print axioms ANNS.NormalTube.AngularFrame.fiberVector_hasFDerivAt
#print axioms ANNS.NormalTube.AngularFrame.velocity_hasFDerivAt
