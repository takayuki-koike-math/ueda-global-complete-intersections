import DPStrictChart

/-! # §2.1. Only the tangent direction survives on the exceptional divisor -/
open TopologicalSpace Filter Set
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Strict
noncomputable section
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {p : X} {r m : ℕ}

variable [T1Space X] (c : Center A p r)
    (e f : ProjectiveAtlas.Frame (H (r+1)) r)
    {w : X → H r} {z : c.space}

theorem tangent_iff (hz : z ∈ (patch c f).source) :
    equations c e f z = 0 ↔ c.direction z = point e 0 := by
  let v := normalized (lead f) (c.direction z)
  have hv : v ≠ 0 := normalized_ne_zero _ _ hz.2
  constructor
  · intro h
    have he : v = lead e v • vector e 0 := by
      apply e.injective
      rw [map_smul,vector,e.apply_symm_apply,Prod.smul_mk,smul_zero,smul_eq_mul,mul_one]
      exact Prod.ext rfl h
    have hm : v ∈ (point e 0).submodule := he.symm ▸
      Submodule.smul_mem _ _ (mem_line (vector e 0) (vector_ne e 0))
    exact (mk_normalized (lead f) (c.direction z) hz.2).symm.trans (line_eq hv hm)
  intro h
  rw [equations,h,point,normalized_mk,map_smul,rest_vector,smul_zero]

theorem meeting (hz : z ∈ (patch c f).source) (h : equations c e f z = 0) :
    z ∈ (patch c e).source := by
  refine ⟨hz.1,?_⟩
  change c.direction z ∈ window e
  rw [(tangent_iff c e f hz).mp h]
  exact point_mem e 0

theorem exceptional_point (hz : z ∈ (patch c f).source) (h : c.proj z = p) :
    equations c e f z = 0 ↔ z = c.exceptional (point e 0) := by
  rw [tangent_iff c e f hz]
  obtain ⟨l,rfl⟩ : z ∈ Set.range c.exceptional := by rw [← c.over_center]; exact h
  exact ⟨congrArg c.exceptional,fun h' => congrArg c.direction h'⟩

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.tangent_iff
#print axioms KT3.CI.DP.Strict.meeting
#print axioms KT3.CI.DP.Strict.exceptional_point
