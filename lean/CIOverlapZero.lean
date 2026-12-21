import JetIdealPower

/-! # The transverse coordinate ideal cuts out the zero section on germs -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.Jet
noncomputable section
variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : Atlas X} {x : X} {z : E} {U V : Opens X}

variable {ι : Type} [Fintype ι] [FiniteDimensional ℂ E]

theorem normal_zero_iff {f : E × (ι → ℂ) → ℂ} (hf : AnalyticAt ℂ f (z,0)) :
    germ hf ∈ normalIdeal z ι ↔ ∀ᶠ y in 𝓝 z, f (y,0) = 0 := by
  rw [← pow_one (normalIdeal z ι),normal_ideal_iff hf 1]
  constructor
  · intro h
    obtain ⟨C,hC⟩ := h.bound
    have ht : Tendsto (fun y => (y,(0 : ι → ℂ))) (𝓝 z) (𝓝 (z,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [ht.eventually hC] with y hy
    apply norm_le_zero_iff.mp
    simpa only [norm_zero,pow_one,mul_zero] using hy
  intro h
  obtain ⟨K,S,hS,hK⟩ := (hf.contDiffAt (n := 1)).exists_lipschitzOnWith
  have ht : Tendsto (fun q : E × (ι → ℂ) => (q.1,(0 : ι → ℂ))) (𝓝 (z,0)) (𝓝 (z,0)) :=
    continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds
  apply IsBigO.of_bound (K : ℝ)
  filter_upwards [hS,ht hS,continuousAt_fst.eventually h] with q hq hc hz
  have hb := hK.dist_le_mul q hq (q.1,0) hc
  rw [hz,dist_zero_right,Prod.dist_eq,dist_self,dist_zero_right,max_eq_right (norm_nonneg _)] at hb
  simpa only [pow_one,norm_norm] using hb


end
end KT3.Jet
#print axioms KT3.Jet.normal_zero_iff
