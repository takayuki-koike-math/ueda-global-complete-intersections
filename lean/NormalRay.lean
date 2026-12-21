module

public import DiskTube

/-! # Small normal cylinders following the metric projection -/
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

/-- The inward normal segment stays over the same point of the zero section. -/
theorem inward (hx : T.radius x < T.bound) :
    ∃ S : Set M, IsPreconnected S ∧ x ∈ S ∧ i (T.N.projection T.z x) ∈ S ∧
      ∀ u ∈ S, T.radius u ≤ T.radius x ∧ T.N.projection T.z u = T.N.projection T.z x := by
  let v := (T.N.toChart T.z).symm x
  have h : normalLength g v = T.radius x := (T.radius_local hx).eq_of_nhds.symm
  have hc : Continuous (fun s : ℝ => rescale s v) :=
    (continuous_const.prodMk (continuous_dilate v.val.2)).subtype_mk _
  have le (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : normalLength g (rescale s v) ≤ T.radius x := by
    change Real.sqrt (squaredLength g (dilate s v.val.2)) ≤ _
    rw [norm_dilate g _ hs.1,← h]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hs.2
  have sub : MapsTo (fun s : ℝ => rescale s v) (Icc 0 1) (normalDisk g F i T.bound) :=
    fun s hs => (le s hs).trans hx.le
  let f := fun s : ℝ => onNormal g F i (rescale s v)
  have hf : ContinuousOn f (Icc 0 1) := (T.N.toChart T.z).continuousOn.comp hc.continuousOn
    (fun _ hs => T.sub (sub hs))
  refine ⟨f '' Icc 0 1,isPreconnected_Icc.image f hf,⟨1,right_mem_Icc.mpr zero_le_one,?_⟩,
    ⟨0,left_mem_Icc.mpr zero_le_one,?_⟩,?_⟩
  · unfold f
    rw [rescale_one]
    exact (T.N.toChart T.z).right_inv (T.in_tube hx)
  · unfold f
    rw [rescale_zero,Neighborhood.on_zero]
    rfl
  · rintro _ ⟨s,hs,rfl⟩
    refine ⟨(T.radius_on (sub hs)).trans_le (le s hs),?_⟩
    have he := congrArg (fun w : normalSet g F i => w.val.1)
      ((T.N.toChart T.z).left_inv (T.sub (sub hs)))
    exact he

def cylinder (B : Set Y) (r : ℝ) : Set M :=
  {x | T.radius x < r ∧ T.N.projection T.z x ∈ B}

theorem open_cylinder {B : Set Y} (ho : IsOpen B) (hr : r ≤ T.bound) :
    IsOpen (T.cylinder B r) :=
  ContinuousOn.isOpen_inter_preimage
    (f := T.N.projection T.z)
    (fun _ hx => (T.N.projection_smoothAt T.z (T.in_tube (lt_of_lt_of_le hx hr))).continuousAt.continuousWithinAt)
    (isOpen_lt T.radius_continuous continuous_const) ho

theorem cylinder_axis {B : Set Y} (hr : 0 < r) {y : Y} (hy : y ∈ B) :
    i y ∈ T.cylinder B r :=
  ⟨(T.radius_image y).trans_lt hr,(T.N.projection_image T.z y).symm ▸ hy⟩

theorem cylinder_connected {B : Set Y} (hb : IsPreconnected B) (hi : Continuous i)
    (hp : 0 < r) (hr : r ≤ T.bound) : IsPreconnected (T.cylinder B r) := by
  refine isPreconnected_of_forall_pair ?_
  intro a ha b hb'
  obtain ⟨S,hS,ha',hS',hs⟩ := T.inward (ha.1.trans_le hr)
  obtain ⟨R,hR,hb'',hR',ht⟩ := T.inward (hb'.1.trans_le hr)
  have H := hb.image i hi.continuousOn
  have H₁ : IsPreconnected (S ∪ i '' B) :=
    IsPreconnected.union _ hS' (show i (T.N.projection T.z a) ∈ i '' B from ⟨_,ha.2,rfl⟩) hS H
  have H₂ : IsPreconnected (S ∪ i '' B ∪ R) :=
    IsPreconnected.union _ (Or.inr ⟨_,hb'.2,rfl⟩) hR' H₁ hR
  refine ⟨S ∪ i '' B ∪ R,?_,Or.inl (Or.inl ha'),Or.inr hb'',H₂⟩
  rintro u ((hu|⟨y,hy,rfl⟩)|hu)
  · exact ⟨(hs u hu).1.trans_lt ha.1,(hs u hu).2.symm ▸ ha.2⟩
  · exact T.cylinder_axis hp hy
  · exact ⟨(ht u hu).1.trans_lt hb'.1,(ht u hu).2.symm ▸ hb'.2⟩

end DiskTube
end ANNS.NormalTube
#print axioms ANNS.NormalTube.DiskTube.inward
#print axioms ANNS.NormalTube.DiskTube.open_cylinder
#print axioms ANNS.NormalTube.DiskTube.cylinder_connected
