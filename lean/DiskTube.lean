module

public import NormalDisk
public import RegularLevel

/-! # Closed disks of uniform radius, and one global continuous defining function -/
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

structure DiskTube (g : NativeMetric E M) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ChartedSpace F Y] (i : Y → M) where
  N : Neighborhood g F i
  z : normalSet g F i
  bound : ℝ
  pos : 0 < bound
  sub : normalDisk g F i bound ⊆ N.source
  compact : IsCompact (normalDisk g F i bound)

namespace DiskTube

theorem exists_of_neighborhood [CompactSpace Y] [Nonempty Y] (N : Neighborhood g F i)
    (h : Continuous i) : Nonempty (DiskTube g F i) := by
  obtain ⟨r,hr,h₁,h₂⟩ := N.uniform_disk h
  exact ⟨⟨N,zeroSection g F i (Classical.arbitrary Y),r,hr,h₁,h₂⟩⟩

variable (T : DiskTube g F i) {x : M} {r : ℝ}

def radius (x : M) : ℝ :=
  if x ∈ T.N.imageTube then min (T.N.radius T.z x) T.bound else T.bound

theorem radius_eq (hx : x ∈ T.N.imageTube) :
    T.radius x = min (T.N.radius T.z x) T.bound := ite_eq_left hx

theorem radius_on {v : normalSet g F i} (hv : v ∈ normalDisk g F i T.bound) :
    T.radius (onNormal g F i v) = normalLength g v := by
  rw [T.radius_eq ⟨v,T.sub hv,rfl⟩,T.N.radius_onNormal T.z (T.sub hv)]
  exact min_eq_left hv

theorem in_tube (h : T.radius x < T.bound) : x ∈ T.N.imageTube := by
  by_contra hn
  exact h.ne (ite_eq_right hn)

theorem radius_local (h : T.radius x < T.bound) :
    T.radius =ᶠ[𝓝 x] T.N.radius T.z := by
  have hx := T.in_tube h
  have hl : T.N.radius T.z x < T.bound :=
    (min_lt_iff.mp ((T.radius_eq hx).symm.trans_lt h)).resolve_right (lt_irrefl _)
  filter_upwards [T.N.imageTube.isOpen.eventually_mem hx,
    (T.N.radius_continuousAt T.z hx).eventually (gt_mem_nhds hl)] with y hy hh
  exact (T.radius_eq hy).trans (min_eq_left (le_of_lt hh))

theorem radius_le (x : M) : T.radius x ≤ T.bound := by
  unfold radius
  split
  · exact min_le_right _ _
  exact le_rfl

theorem closed_disk (hr : r < T.bound) :
    {x | T.radius x ≤ r} = onNormal g F i '' (normalDisk g F i r) := by
  ext x
  constructor
  · intro hx
    have hn := lt_of_le_of_lt (show T.radius x ≤ r from hx) hr
    exact ⟨(T.N.toChart T.z).symm x,(T.radius_local hn).eq_of_nhds.symm.trans_le hx,
      (T.N.toChart T.z).right_inv (T.in_tube hn)⟩
  · rintro ⟨v,hv,rfl⟩
    have h : normalLength g v ≤ r := hv
    exact (T.radius_on (v := v) (h.trans hr.le)).trans_le h

theorem radius_continuous : Continuous T.radius := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ T.N.imageTube
  · have he : T.radius =ᶠ[𝓝 x] fun y => min (T.N.radius T.z y) T.bound :=
      (T.N.imageTube.isOpen.eventually_mem hx).mono fun _ h => T.radius_eq h
    rw [ContinuousAt,he.eq_of_nhds]
    exact Tendsto.congr' he.symm ((T.N.radius_continuousAt T.z hx).min continuousAt_const)
  · let K := onNormal g F i '' (normalDisk g F i T.bound)
    have hc : IsCompact K :=
      T.compact.image_of_continuousOn ((T.N.toChart T.z).continuousOn.mono T.sub)
    have hk : x ∈ Kᶜ := fun ⟨v,hv,he⟩ => hx ⟨v,T.sub hv,he⟩
    suffices he : (fun _ : M => T.bound) =ᶠ[𝓝 x] T.radius from
      by rw [ContinuousAt,← he.eq_of_nhds]; exact Tendsto.congr' he tendsto_const_nhds
    filter_upwards [hc.isClosed.isOpen_compl.eventually_mem hk] with y hy
    refine (le_antisymm (T.radius_le y) (le_of_not_gt ?_)).symm
    intro h
    exact hy ⟨(T.N.toChart T.z).symm y,((T.radius_local h).eq_of_nhds.symm.trans_lt h).le,
      (T.N.toChart T.z).right_inv (T.in_tube h)⟩

theorem radius_image (y : Y) : T.radius (i y) = 0 := by
  rw [T.radius_eq (T.N.contains_image y),T.N.radius_image, min_eq_left T.pos.le]

theorem positive (hx : x ∉ range i) : 0 < T.radius x := by
  by_cases h : x ∈ T.N.imageTube
  · rw [T.radius_eq h]
    exact lt_min ((T.N.radius_positive_iff T.z h).mpr hx) T.pos
  exact T.pos.trans_eq (show T.radius x = T.bound from ite_eq_right h).symm

end DiskTube
end ANNS.NormalTube
#print axioms ANNS.NormalTube.DiskTube.exists_of_neighborhood
#print axioms ANNS.NormalTube.DiskTube.closed_disk
#print axioms ANNS.NormalTube.DiskTube.radius_continuous
#print axioms ANNS.NormalTube.DiskTube.positive
