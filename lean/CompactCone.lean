import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A compact convex comparison set joining a small ball to the normalization point -/
namespace KT3
open Set Topology Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem compact_cone {K : Set E} (hK : IsCompact K) (p : E) :
    IsCompact (convexJoin ℝ K {p}) := by
  let f : E × ℝ → E := fun t => (1 - t.2) • t.1 + t.2 • p
  have he : convexJoin ℝ K {p} = f '' (K ×ˢ Icc (0 : ℝ) 1) := by
    ext z
    rw [mem_convexJoin]
    constructor
    · rintro ⟨x,hx,y,hy,h⟩
      rw [mem_singleton_iff] at hy
      rw [hy,segment_eq_image] at h
      obtain ⟨u,hu,rfl⟩ := h
      exact ⟨(x,u),⟨hx,hu⟩,rfl⟩
    · rintro ⟨⟨x,u⟩,⟨hx,hu⟩,rfl⟩
      refine ⟨x,hx,p,rfl,?_⟩
      rw [segment_eq_image]
      exact ⟨u,hu,rfl⟩
  rw [he]
  exact (hK.prod isCompact_Icc).image (by unfold f; fun_prop)

theorem compact_comparison [FiniteDimensional ℝ E] {U S : Set E} {x p : E}
    (ho : IsOpen U) (hc : Convex ℝ U) (hx : x ∈ U) (hp : p ∈ U) (hs : S ∈ 𝓝 x) :
    ∃ K ∈ 𝓝 x, IsCompact K ∧ K ⊆ S ∧
      ∃ M, K ⊆ M ∧ IsCompact M ∧ Convex ℝ M ∧ M ⊆ U ∧ p ∈ M := by
  let := FiniteDimensional.proper ℝ E
  obtain ⟨r,hr,hs'⟩ := nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem hs (ho.mem_nhds hx))
  have hk : IsCompact (closedBall x r) := isCompact_closedBall x r
  exact ⟨_,closedBall_mem_nhds _ hr,hk,hs'.trans inter_subset_left,
    convexJoin ℝ (closedBall x r) {p},subset_convexJoin_left (singleton_nonempty p),
    compact_cone hk p,(convex_closedBall x r).convexJoin (convex_singleton p),
    convexJoin_subset (hs'.trans inter_subset_right) (singleton_subset_iff.mpr hp) hc,
    subset_convexJoin_right ⟨x,mem_closedBall_self hr.le⟩ (mem_singleton p)⟩

end KT3
#print axioms KT3.compact_cone
#print axioms KT3.compact_comparison
