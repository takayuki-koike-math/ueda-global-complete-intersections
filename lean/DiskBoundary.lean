module

public import DiskTube

/-! # Both oriented boundary atlases of a small normal disk bundle -/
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
open EmbeddedBoundary PositiveAtlas
variable (T : DiskTube g F i) {x : M} {r : ℝ}

theorem regular (hp : 0 < T.radius x) (hr : T.radius x < T.bound) :
    RegularAt E T.radius x := by
  refine ⟨⟨{y | 0 < T.radius y ∧ T.radius y < T.bound},
    (isOpen_lt continuous_const T.radius_continuous).inter
      (isOpen_lt T.radius_continuous continuous_const),⟨hp,hr⟩,?_⟩,?_⟩
  · intro y hy
    have he := T.radius_local hy.2
    exact ((T.N.radius_smoothAt T.z (T.in_tube hy.2) (lt_of_lt_of_eq hy.1 he.eq_of_nhds)).congr_of_eventuallyEq he).contMDiffWithinAt
  rw [(T.radius_local hr).mfderiv_eq]
  exact T.N.radius_surjective T.z (T.in_tube hr) (hp.trans_eq (T.radius_local hr).eq_of_nhds)

theorem regular_plus (hp : 0 < r) (hr : r < T.bound) (x : M) (hx : T.radius x - r = 0) :
    RegularAt E (fun y => T.radius y - r) x := by
  have h := sub_eq_zero.mp hx
  obtain ⟨⟨U,ho,hm,hs⟩,hd⟩ := T.regular (hp.trans_eq h.symm) (h.trans_lt hr)
  refine ⟨⟨U,ho,hm,hs.sub contMDiffOn_const⟩,?_⟩
  have hf := ((hs x hm).contMDiffAt (ho.mem_nhds hm)).mdifferentiableAt (by simp)
  change Surjective (mfderiv JM JR (T.radius - fun _ => r) x)
  rw [mfderiv_sub hf mdifferentiableAt_const,mfderiv_const,sub_zero]
  exact hd

theorem regular_minus (hp : 0 < r) (hr : r < T.bound) (x : M) (hx : r - T.radius x = 0) :
    RegularAt E (fun y => r - T.radius y) x := by
  have h := (sub_eq_zero.mp hx).symm
  obtain ⟨⟨U,ho,hm,hs⟩,hd⟩ := T.regular (hp.trans_eq h.symm) (h.trans_lt hr)
  refine ⟨⟨U,ho,hm,contMDiffOn_const.sub hs⟩,?_⟩
  have hf := ((hs x hm).contMDiffAt (ho.mem_nhds hm)).mdifferentiableAt (by simp)
  change Surjective (mfderiv JM JR ((fun _ => r) - T.radius) x)
  rw [mfderiv_sub mdifferentiableAt_const hf,mfderiv_const,zero_sub]
  intro y
  obtain ⟨v,hv⟩ := hd (-y)
  exact ⟨v,(congrArg Neg.neg hv).trans (neg_neg _)⟩

variable {n : ℕ} (A : PositiveAtlas E M n) (hd : Module.finrank ℝ E = n+1)
    (hp : 0 < r) (hr : r < T.bound)

def innerChart (x : M) : LevelChart A (fun y => r - T.radius y) x :=
  Classical.choice (A.level_cover (continuous_const.sub T.radius_continuous)
    (T.regular_minus hp hr) hd x)

def outerChart (x : M) : LevelChart A (fun y => T.radius y - r) x :=
  Classical.choice (A.level_cover (T.radius_continuous.sub continuous_const)
    (T.regular_plus hp hr) hd x)

end DiskTube
end ANNS.NormalTube
#print axioms ANNS.NormalTube.DiskTube.regular
#print axioms ANNS.NormalTube.DiskTube.innerChart
#print axioms ANNS.NormalTube.DiskTube.outerChart
