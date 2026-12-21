import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Sequences

/-! # Uniform convergence by testing moving points of compact sets -/
namespace KT3.CompactLimit
open Filter Set Topology

variable {E F : Type} [MetricSpace E] [MetricSpace F] {K : Set E}
   {u : ℕ → E → F} {f : E → F}

theorem moving (hu : TendstoUniformlyOn u f atTop K)
    (hc : ContinuousOn f K) {x : E} (hx : x ∈ K) {z : ℕ → E}
    (hz : ∀ n, z n ∈ K) (ht : Tendsto z atTop (𝓝 x))
    {ν : ℕ → ℕ} (hν : Tendsto ν atTop atTop) :
    Tendsto (fun n => u (ν n) (z n)) atTop (𝓝 (f x)) := by
  have hp := (hc x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hz⟩)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [hν.eventually (Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos hε)),
    Metric.tendsto_nhds.mp hp _ (half_pos hε)] with n hn he
  exact (dist_triangle _ (f (z n)) _).trans_lt (by
    simpa only [add_halves, Function.comp_apply] using add_lt_add ((dist_comm _ _).trans_lt (hn _ (hz n))) he)

theorem uniform (hK : IsCompact K) (hc : ContinuousOn f K)
    (h : ∀ x ∈ K, ∀ z : ℕ → E, (∀ n, z n ∈ K) → Tendsto z atTop (𝓝 x) →
      ∀ ν : ℕ → ℕ, Tendsto ν atTop atTop →
        Tendsto (fun n => u (ν n) (z n)) atTop (𝓝 (f x))) :
    TendstoUniformlyOn u f atTop K := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose ν hν z hz he using hn
  obtain ⟨x,hx,ψ,hψ,ht⟩ := hK.tendsto_subseq (x := z) hz
  have hp := (hc x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨ht,Eventually.of_forall fun n => hz (ψ n)⟩)
  have hν' : Tendsto ν atTop atTop := tendsto_atTop_mono hν tendsto_id
  have hq := h x hx _ (fun n => hz (ψ n)) ht _ (hν'.comp hψ.tendsto_atTop)
  have hd := hp.dist hq
  rw [dist_self] at hd
  obtain ⟨n,hn⟩ := (hd.eventually (gt_mem_nhds hε)).exists
  exact (he (ψ n)).not_gt hn

end KT3.CompactLimit
#print axioms KT3.CompactLimit.moving
#print axioms KT3.CompactLimit.uniform
