module

public import NormalRay

/-! # A neighborhood basis of cylinders -/
@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 7600
namespace ANNS.NormalTube

open Bundle NormalGeometry
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 65536
variable {F E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
    {Y M : Type} [TopologicalSpace Y] [ChartedSpace F Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "JM" => 𝓘(ℝ,E)
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "JT" => (ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E))
local notation "TM" => TangentBundle 𝓘(ℝ,E) M


variable {g : NativeMetric E M} {i : Y → M} [T2Space M]

namespace DiskTube
variable (T : DiskTube g F i) {x : M} {r : ℝ}

theorem cylinder_basis [CompactSpace M] [T2Space Y] {U : Set M} (hU : IsOpen U)
    (y : Y) (hy : i y ∈ U) :
    ∃ B ∈ 𝓝 y, ∃ r : ℝ, 0 < r ∧ r ≤ T.bound ∧ T.cylinder B r ⊆ U := by
  let K := {x | T.radius x ≤ T.bound / 2} ∩ Uᶜ
  have hk : IsCompact K :=
    ((isClosed_le T.radius_continuous continuous_const).inter hU.isClosed_compl).isCompact
  have hp : ContinuousOn (T.N.projection T.z) K := fun x hx =>
    (T.N.projection_smoothAt T.z (T.in_tube (lt_of_le_of_lt hx.1
      (half_lt_self T.pos)))).continuousAt.continuousWithinAt
  let f : M → Y × ℝ := fun x => (T.N.projection T.z x,T.radius x)
  have hc : IsCompact (f '' K) := hk.image_of_continuousOn (hp.prodMk T.radius_continuous.continuousOn)
  have hm : (y,(0:ℝ)) ∈ (f '' K)ᶜ := by
    rintro ⟨x,hx,he⟩
    have hz : T.radius x = 0 := congrArg Prod.snd he
    have hi : T.N.projection T.z x = y := congrArg Prod.fst he
    have hx' : x ∈ range i := by_contra fun h => (T.positive h).ne hz.symm
    obtain ⟨z,rfl⟩ := hx'
    rw [T.N.projection_image] at hi
    exact hx.2 (hi.symm ▸ hy)
  obtain ⟨B,hB,V,hV,hBV⟩ := mem_nhds_prod_iff.mp (hc.isClosed.isOpen_compl.mem_nhds hm)
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨B,hB,min δ (T.bound/2),lt_min hδ (half_pos T.pos),
    (min_le_right _ _).trans (half_lt_self T.pos).le,?_⟩
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := lt_min_iff.mp hx.1
  have hn : 0 ≤ T.radius x := by
    rw [(T.radius_local (hx₂.trans (half_lt_self T.pos))).eq_of_nhds]
    exact T.N.radius_nonneg T.z _
  by_contra h
  exact hBV (show f x ∈ B ×ˢ V from ⟨hx.2,hd (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hn]
    exact hx₁)⟩) ⟨x,⟨hx₂.le,h⟩,rfl⟩

end DiskTube
end ANNS.NormalTube
#print axioms ANNS.NormalTube.DiskTube.cylinder_basis
