import NormalFiberVelocity

/-! # The initial velocities form an isometric copy of the normal plane -/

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

variable [T2Space M]
    (hc : ContinuousAt V.e (y,0))
    (hs : ContMDiffAt (ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,ℂ)) 𝓘(ℝ,E) ∞ V.exponentialMap (y,0))

include hc hs in
theorem velocity_limit (z : ℂ) :
    Tendsto (fun t : ℝ => t⁻¹ • V.fiberVector y (t • z))
      (𝓝[≠] (0:ℝ)) (𝓝 (V.velocity y z)) := by
  have ha : HasDerivAt (fun t : ℝ => t • z) z 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const z
  have hb : HasFDerivAt (V.fiberVector y) (V.velocity y) ((fun t : ℝ => t • z) 0) := by
    simpa only [zero_smul] using V.fiberVector_hasFDerivAt y hc hs
  have hr := (hb.comp_hasDerivAt 0 ha).tendsto_slope_zero
  simpa only [comp_apply,zero_add,zero_smul,V.fiberVector_zero,sub_zero] using hr

include hc hs in
theorem velocity_mem (z : ℂ) : V.velocity y z ∈ perpendicular g F i y := by
  let N : Submodule ℝ E := perpendicular g F i y
  have h : IsClosed (N : Set E) := N.isClosed_of_finiteDimensional
  exact h.mem_of_tendsto (V.velocity_limit y hc hs z) (Eventually.of_forall
    (fun t => N.smul_mem t⁻¹ (V.fiberVector_mem y (t • z))))

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem fiberVector_inner (z : ℂ) :
    g.inner (i y) (V.fiberVector y z) (V.fiberVector y z) = ‖z‖^2 := by
  rw [← V.fiberVector_norm y z]
  have hn : 0 ≤ g.inner (i y) (V.fiberVector y z) (V.fiberVector y z) := by
    by_cases h : V.fiberVector y z = 0
    · rw [h,map_zero]
    exact (g.pos _ _ h).le
  exact (Real.sq_sqrt hn).symm

include hc hs in
theorem velocity_inner (z : ℂ) :
    g.inner (i y) (V.velocity y z) (V.velocity y z) = ‖z‖^2 := by
  let b : E →L[ℝ] E →L[ℝ] ℝ := g.inner (i y)
  have h : Continuous (fun v : E => b v v) := b.continuous.clm_apply continuous_id
  have hl := (h.tendsto _).comp (V.velocity_limit y hc hs z)
  refine tendsto_nhds_unique hl ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  have he : b (V.fiberVector y (t • z)) (V.fiberVector y (t • z)) = ‖t • z‖^2 :=
    V.fiberVector_inner y _
  change ‖z‖ ^ 2 = b (t⁻¹ • V.fiberVector y (t • z)) (t⁻¹ • V.fiberVector y (t • z))
  rw [map_smul,map_smul,smul_apply,smul_eq_mul,smul_eq_mul,
    he,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  field_simp

include hc hs in
theorem velocity_norm (z : ℂ) :
    Real.sqrt (g.inner (i y) (V.velocity y z) (V.velocity y z)) = ‖z‖ := by
  rw [V.velocity_inner y hc hs,Real.sqrt_sq (norm_nonneg _)]

include hc hs in
theorem velocity_ne {z : ℂ} (hz : z ≠ 0) :
    V.velocity y z ≠ 0 := by
  intro h
  have he := V.velocity_norm y hc hs z
  rw [h,map_zero,Real.sqrt_zero] at he
  exact hz (norm_eq_zero.mp he.symm)

include hc hs in
theorem velocity_injective : Injective (V.velocity y) :=
  fun u v h => sub_eq_zero.mp <| by
    by_contra hn
    exact V.velocity_ne y hc hs hn (by rw [map_sub,h,sub_self])

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem velocity_of_linear (L : ℂ →L[ℝ] E)
    (h : ∀ z, V.fiberVector y z = L z) : V.velocity y = L := by
  rw [velocity,show V.fiberVector y = L from funext h]
  exact L.hasFDerivAt.fderiv

end AngularFrame
end
end ANNS.NormalTube

#print axioms ANNS.NormalTube.AngularFrame.velocity_limit
#print axioms ANNS.NormalTube.AngularFrame.velocity_mem
#print axioms ANNS.NormalTube.AngularFrame.velocity_norm
#print axioms ANNS.NormalTube.AngularFrame.velocity_injective
#print axioms ANNS.NormalTube.AngularFrame.velocity_of_linear
