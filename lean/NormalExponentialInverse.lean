module

public import NormalCoordinates

/-! # The normal exponential in orthonormal coordinates -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.NormalTube

open Bundle NormalGeometry
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 65536
variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
variable
    {Y M : Type*} [TopologicalSpace Y] [ChartedSpace F Y] 
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "JM" => 𝓘(ℝ,E)
local notation "JY" => 𝓘(ℝ,F)
local notation "JT" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,E)
local notation "TM" => TangentBundle 𝓘(ℝ,E) M

variable (g : NativeMetric E M) {i : Y → M}
    (hi : Manifold.IsSmoothEmbedding 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ i)


open LocalPlane


local notation "JD" => ModelWithCorners.prod 𝓘(ℝ,F) 𝓘(ℝ,ℂ)
local notation "JC" => 𝓘(ℝ,ℂ)


namespace Neighborhood

variable [FiniteDimensional ℝ E] [T2Space M] {g} (N : Neighborhood g F i)
    (z : normalSet g F i) (e : (Y × ℂ) ≃ normalSet g F i) {q : Y × ℂ}

theorem normal_left (h : e q ∈ N.source) :
    e.symm ((N.toChart z).symm (onNormal g F i (e q))) = q := by
  change e.symm ((N.toChart z).symm ((N.toChart z) (e q))) = q
  rw [(N.toChart z).left_inv h,e.symm_apply_apply]

theorem normal_right {x : M} (h : x ∈ N.imageTube) :
    onNormal g F i (e (e.symm ((N.toChart z).symm x))) = x := by
  rw [e.apply_symm_apply]
  exact (N.toChart z).right_inv h

variable [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,F) ∞ Y]

include hi in
/-- The whole part of the tube over a neighbourhood of the chosen point has
smooth normal coordinates with a smooth inverse and bijective differential. -/
theorem exists_normal_coordinates (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 2) (p : Y) :
    ∃ (f : (Y × ℂ) ≃ normalSet g F i) (U : Set Y), IsOpen U ∧ p ∈ U ∧
      (∀ q, (f q).val.1 = q.1) ∧ (∀ q, normalLength g (f q) = ‖q.2‖) ∧
      (∀ y ∈ U, ∀ t : ℂ, ContinuousAt f (y,t)) ∧
      ∀ q : Y × ℂ, q.1 ∈ U → f q ∈ N.source →
        ContMDiffAt JD JM ∞ (onNormal g F i ∘ f) q ∧
        ContMDiffAt JM JD ∞ (f.symm ∘ (N.toChart z).symm) (onNormal g F i (f q)) ∧
        Bijective (mfderiv JD JM (onNormal g F i ∘ f) q) := by
  obtain ⟨f,hb,hl,h⟩ := exists_local_coordinates g hi hdim p
  obtain ⟨U,hU,ho,hp⟩ := mem_nhds_iff.mp h
  refine ⟨f,U,ho,hp,hb,hl,fun y hy t => ((hU hy).1 t).1,?_⟩
  intro q hy hv
  have hf : ContMDiffAt JD JM ∞ (onNormal g F i ∘ f) q :=
    ((exponential_smooth g).contMDiffAt ((domain_open g).mem_nhds (N.domain _ hv))).comp q
      (f := fun r => (f r).val.2) (g := exponential g) ((hU hy).1 q.2).2
  have hk : ContMDiffAt JM JD ∞ (f.symm ∘ (N.toChart z).symm) (onNormal g F i (f q)) := by
    have hx : onNormal g F i (f q) ∈ N.imageTube := ⟨f q,hv,rfl⟩
    apply (hU hy).2 _ _ _ (N.toChart_inverse z hx)
    exact (congrArg (fun w : normalSet g F i => w.val.1) ((N.toChart z).left_inv hv)).trans (hb q)
  refine ⟨hf,hk,bijective_normal_derivative hdim hf hk ?_⟩
  filter_upwards [((hU hy).1 q.2).1.preimage_mem_nhds (N.isOpen.mem_nhds hv)] with w hw
  exact N.normal_left z f hw

end Neighborhood
end ANNS.NormalTube

#print axioms ANNS.NormalTube.Neighborhood.normal_left
#print axioms ANNS.NormalTube.Neighborhood.normal_right
#print axioms ANNS.NormalTube.Neighborhood.exists_normal_coordinates