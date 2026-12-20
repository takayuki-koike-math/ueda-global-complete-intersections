import NormalLocalPlane
import DiskAngular

/-! # Smooth local normal exponentials on disks of uniform radius -/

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

namespace AngularFrame

variable (V : AngularFrame g F i) (T : DiskTube g F i) {q : Y × ℂ}

def exponentialMap (q : Y × ℂ) := onNormal g F i (V.e q)

theorem exponentialMap_zero [T2Space M] (y : Y) : V.exponentialMap (y,0) = i y := by
  have h : normalLength g (V.e (y,0)) = 0 := (V.length _).trans norm_zero
  rw [exponentialMap,normalLength_zero h,V.base,Neighborhood.on_zero]

theorem exponentialMap_circle (t : ℝ) (p : Y × ℝ) :
    V.exponentialMap (p.1,t • KT3.Normal.dir p.2) = V.circle t p := rfl

theorem exponentialMap_in_tube (h : ‖q.2‖ ≤ T.bound) : V.e q ∈ T.N.source :=
  T.sub ((V.length q).trans_le h)

theorem exponentialMap_smoothAt [T2Space M] (h : ‖q.2‖ ≤ T.bound)
    (hs : ContMDiffAt JD JT ∞ (fun r => (V.e r).val.2) q) :
    ContMDiffAt JD JM ∞ V.exponentialMap q :=
  ((exponential_smooth g).contMDiffAt ((domain_open g).mem_nhds
    (T.N.domain _ (V.exponentialMap_in_tube T h)))).comp q
      (f := fun r => (V.e r).val.2) (g := exponential g) hs

theorem exponentialMap_injective :
    InjOn V.exponentialMap {q : Y × ℂ | ‖q.2‖ ≤ T.bound} := by
  intro p hp q hq h
  exact V.e.injective (T.N.injective (V.exponentialMap_in_tube T hp)
    (V.exponentialMap_in_tube T hq) h)

variable [T2Space M]

theorem exponentialMap_projection (h : ‖q.2‖ ≤ T.bound) :
    T.N.projection T.z (V.exponentialMap q) = q.1 := by
  change ((T.N.toChart T.z).symm ((T.N.toChart T.z) (V.e q))).val.1 = q.1
  rw [(T.N.toChart T.z).left_inv (V.exponentialMap_in_tube T h)]
  exact V.base q

theorem exponentialMap_radius (h : ‖q.2‖ ≤ T.bound) :
    T.radius (V.exponentialMap q) = ‖q.2‖ :=
  (T.radius_on (v := V.e q) ((V.length q).trans_le h)).trans (V.length q)

/-- The footprint of a normal disk over a given base set. -/
theorem exponentialMap_image (U : Set Y) :
    V.exponentialMap '' (U ×ˢ Metric.ball (0 : ℂ) T.bound) =
      {x | T.N.projection T.z x ∈ U ∧ T.radius x < T.bound} := by
  ext x
  constructor
  · rintro ⟨q,hq,rfl⟩
    have h : ‖q.2‖ < T.bound := mem_ball_zero_iff.mp hq.2
    exact ⟨(V.exponentialMap_projection T h.le).symm ▸ hq.1,
      (V.exponentialMap_radius T h.le).trans_lt h⟩
  · rintro ⟨hu,hr⟩
    let v := (T.N.toChart T.z).symm x
    let q := V.e.symm v
    have he : V.e q = v := V.e.apply_symm_apply _
    have hn : ‖q.2‖ = T.radius x := by
      rw [← V.length q,he]
      exact (T.radius_local hr).eq_of_nhds.symm
    have hb : q.1 = T.N.projection T.z x := by
      rw [← V.base q,he]
      rfl
    refine ⟨q,⟨hb.symm ▸ hu,mem_ball_zero_iff.mpr (hn.trans_lt hr)⟩,?_⟩
    rw [exponentialMap,he]
    exact (T.N.toChart T.z).right_inv (T.in_tube hr)

theorem exponentialMap_open_image {U : Set Y} (h : IsOpen U) :
    IsOpen (V.exponentialMap '' (U ×ˢ Metric.ball (0 : ℂ) T.bound)) := by
  rw [V.exponentialMap_image T U]
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hu,hr⟩
  have hc := (T.N.projection_smoothAt T.z (T.in_tube hr)).continuousAt
  exact inter_mem (hc.preimage_mem_nhds (h.mem_nhds hu))
    ((T.radius_continuous.continuousAt (x := x)).preimage_mem_nhds (gt_mem_nhds hr))

end AngularFrame

namespace DiskTube

variable [T2Space M] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ Y] (T : DiskTube g F i)

/-- Above a neighbourhood of each base point a single orthonormal frame makes
the actual normal exponential smooth on the whole open disk of uniform radius. -/
theorem exists_local_exponential (hi : Manifold.IsSmoothEmbedding JY JM ∞ i)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 2) (p : Y) :
    ∃ (V : AngularFrame g F i) (U : Set Y), IsOpen U ∧ p ∈ U ∧
      (∀ y ∈ U, ∀ z : ℂ, ContinuousAt V.e (y,z)) ∧
      ContMDiffOn JD JM ∞ V.exponentialMap (U ×ˢ Metric.ball (0 : ℂ) T.bound) ∧
      ∀ q ∈ U ×ˢ Metric.ball (0 : ℂ) T.bound,
        T.N.projection T.z (V.exponentialMap q) = q.1 ∧ T.radius (V.exponentialMap q) = ‖q.2‖ := by
  obtain ⟨e,hb,hl,h⟩ := exists_local_plane g hi hdim p
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp h
  let V : AngularFrame g F i := ⟨e,hb,hl⟩
  refine ⟨V,U,ho,hp,fun y hy z => (hU hy z).1,?_,?_⟩
  · intro q hq
    have hr : ‖q.2‖ < T.bound := mem_ball_zero_iff.mp hq.2
    exact (V.exponentialMap_smoothAt T hr.le (hU hq.1 q.2).2).contMDiffWithinAt
  · intro q hq
    have hr : ‖q.2‖ < T.bound := mem_ball_zero_iff.mp hq.2
    exact ⟨V.exponentialMap_projection T hr.le,V.exponentialMap_radius T hr.le⟩

end DiskTube
end
end ANNS.NormalTube

#print axioms ANNS.NormalTube.AngularFrame.exponentialMap_smoothAt
#print axioms ANNS.NormalTube.AngularFrame.exponentialMap_injective
#print axioms ANNS.NormalTube.AngularFrame.exponentialMap_zero
#print axioms ANNS.NormalTube.AngularFrame.exponentialMap_projection
#print axioms ANNS.NormalTube.AngularFrame.exponentialMap_radius
#print axioms ANNS.NormalTube.AngularFrame.exponentialMap_image
#print axioms ANNS.NormalTube.AngularFrame.exponentialMap_open_image
#print axioms ANNS.NormalTube.DiskTube.exists_local_exponential