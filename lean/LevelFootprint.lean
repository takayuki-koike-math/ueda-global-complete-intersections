module

public import DiskBoundary
public import LevelBoundary

/-! # Shrinking each level chart to the domain of a local normal frame -/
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


variable {n : ℕ} {A : PositiveAtlas E M n} {u : M → ℝ}

def shrink (B : LevelChart A u x) (V : Set M) (h : V ∈ 𝓝 x) :
    LevelChart A u x where
  a := ⟨B.a.e.restr V,B.a.fwd.mono (fun _ hy => hy.1),B.a.inv.mono (fun _ hy => hy.1)⟩
  mem := ⟨B.mem,mem_interior_iff_mem_nhds.mpr h⟩
  sub := fun _ hy => B.sub hy.1
  sign := B.sign
  unit := B.unit
  positive := fun y hy => B.positive y hy.1
  side := fun y hy => B.side y hy.1
  levels := fun y hy => B.levels y hy.1
  height := fun y hy => B.height y hy.1

variable (U : Y → Set Y) (hU : ∀ y, U y ∈ 𝓝 y)

def zone (r : ℝ) (x : M) : Set M :=
  if T.radius x = r then T.N.imageTube ∩ T.N.projection T.z ⁻¹' U (T.N.projection T.z x)
  else {w | T.radius w ≠ r}

include hU in
theorem zone_mem (hr : r < T.bound) (x : M) : T.zone U r x ∈ 𝓝 x := by
  unfold zone
  split_ifs with h
  · have hm := T.in_tube (h.trans_lt hr)
    exact inter_mem ((T.N.toChart T.z).open_target.mem_nhds hm)
      ((T.N.projection_smoothAt T.z hm).continuousAt.preimage_mem_nhds (hU _))
  · exact (isOpen_ne_fun T.radius_continuous continuous_const).mem_nhds h

def localChart (hr : r < T.bound) (x : M) (B : LevelChart A u x) :=
  shrink B (T.zone U r x) (T.zone_mem U hU hr x)

theorem footprint (hr : r < T.bound) (x : M) (B : LevelChart A u x)
    {y : M} (hy : y ∈ (T.localChart U hU hr x B).patch.ambient)
    (he : T.radius y = r) : T.radius x = r ∧ T.N.projection T.z y ∈ U (T.N.projection T.z x) := by
  have hz : y ∈ T.zone U r x := interior_subset hy.2
  unfold zone at hz
  split_ifs at hz with h
  · exact ⟨h,hz.2⟩
  · exact False.elim (hz he)

end DiskTube
end ANNS.NormalTube
#print axioms ANNS.NormalTube.DiskTube.zone_mem
#print axioms ANNS.NormalTube.DiskTube.footprint
