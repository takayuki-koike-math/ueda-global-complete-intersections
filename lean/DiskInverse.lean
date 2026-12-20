import NormalExponentialInverse
import DiskExponential

/-! # The normal exponential in Cartesian disk coordinates -/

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


variable [T2Space M]

namespace AngularFrame

variable (V : AngularFrame g F i) (T : DiskTube g F i) {q : Y × ℂ}

theorem exponentialMap_left (h : ‖q.2‖ ≤ T.bound) :
    (V.e.symm ∘ (T.N.toChart T.z).symm) (V.exponentialMap q) = q :=
  T.N.normal_left T.z V.e (V.exponentialMap_in_tube T h)

theorem exponentialMap_right {x : M} (h : x ∈ T.N.imageTube) :
    V.exponentialMap ((V.e.symm ∘ (T.N.toChart T.z).symm) x) = x :=
  T.N.normal_right T.z V.e h

theorem exponentialMap_left_germ (h : ‖q.2‖ < T.bound) :
    (V.e.symm ∘ (T.N.toChart T.z).symm) ∘ V.exponentialMap =ᶠ[𝓝 q] id := by
  filter_upwards [(continuous_snd.norm.tendsto q).eventually (gt_mem_nhds h)] with r hr
  exact V.exponentialMap_left T (le_of_lt hr)

end AngularFrame

namespace DiskTube

variable [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ Y] (T : DiskTube g F i)

/-- The normal exponential and its inverse are smooth up to and including the
closed disk, since it lies in the open source of the tubular neighbourhood. -/
theorem exists_local_inverse_closed (hi : Manifold.IsSmoothEmbedding JY JM ∞ i)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 2) (p : Y) :
    ∃ (V : AngularFrame g F i) (U : Set Y), IsOpen U ∧ p ∈ U ∧
      (∀ y ∈ U, ∀ z : ℂ, ContinuousAt V.e (y,z)) ∧
      ∀ q : Y × ℂ, q.1 ∈ U → ‖q.2‖ ≤ T.bound →
        ContMDiffAt JD JM ∞ V.exponentialMap q ∧
        ContMDiffAt JM JD ∞ (V.e.symm ∘ (T.N.toChart T.z).symm) (V.exponentialMap q) ∧
        Function.Bijective (mfderiv JD JM V.exponentialMap q) := by
  obtain ⟨f,U,ho,hp,hb,hl,hc,h⟩ := T.N.exists_normal_coordinates hi T.z hdim p
  exact ⟨⟨f,hb,hl⟩,U,ho,hp,hc,fun q hy hr => h q hy (T.sub ((hl q).trans_le hr))⟩

theorem exists_local_inverse (hi : Manifold.IsSmoothEmbedding JY JM ∞ i)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 2) (p : Y) :
    ∃ (V : AngularFrame g F i) (U : Set Y), IsOpen U ∧ p ∈ U ∧
      (∀ y ∈ U, ∀ z : ℂ, ContinuousAt V.e (y,z)) ∧
      ∀ q ∈ U ×ˢ Metric.ball (0 : ℂ) T.bound,
        ContMDiffAt JD JM ∞ V.exponentialMap q ∧
        ContMDiffAt JM JD ∞ (V.e.symm ∘ (T.N.toChart T.z).symm) (V.exponentialMap q) ∧
        Function.Bijective (mfderiv JD JM V.exponentialMap q) := by
  obtain ⟨V,U,ho,hp,hc,h⟩ := T.exists_local_inverse_closed hi hdim p
  exact ⟨V,U,ho,hp,hc,fun q hq => h q hq.1 (mem_ball_zero_iff.mp hq.2).le⟩

end DiskTube
end
end ANNS.NormalTube

#print axioms ANNS.NormalTube.AngularFrame.exponentialMap_left
#print axioms ANNS.NormalTube.AngularFrame.exponentialMap_right
#print axioms ANNS.NormalTube.AngularFrame.exponentialMap_left_germ
#print axioms ANNS.NormalTube.DiskTube.exists_local_inverse_closed
#print axioms ANNS.NormalTube.DiskTube.exists_local_inverse