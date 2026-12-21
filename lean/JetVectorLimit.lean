import JetVector

/-! # Leading terms along transverse curves in arbitrary codimension -/
open Filter Asymptotics ANNS.ChapterIII.Hardy
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace KT3.VectorJet
noncomputable section
open KT3.JetEquations
variable {ι : Type} {d : ℕ}
    {z w : ℂ → ι → ℂ} {v u : ι → ℂ}

def Leading (a : ℂ → ι → ℂ) (d : ℕ) (v : ι → ℂ) : Prop :=
  Tendsto (fun t : ℂ => (t^(d+2))⁻¹ • a t) (𝓝[≠] 0) (𝓝 v)

theorem scaled_line (v : ι → ℂ) : Scaled (fun t => t • v) v := by
  apply (tendsto_const_nhds (x := v)).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (inv_smul_smul₀ (show t ≠ 0 from ht) v).symm

theorem Scaled.tendsto_zero (hz : Scaled z v) : Tendsto z (𝓝[≠] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℂ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := ht.smul hz
  rw [zero_smul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t hne
  exact smul_inv_smul₀ (show t ≠ 0 from hne) _

theorem Leading.add (hz : Leading z d v) (hw : Leading w d u) :
    Leading (fun t => z t + w t) d (v + u) := by
  unfold Leading at *
  simpa only [smul_add] using hz.add hw

theorem Leading.sub (hz : Leading z d v) (hw : Leading w d u) :
    Leading (fun t => z t - w t) d (v - u) := by
  unfold Leading at *
  simpa only [smul_sub] using hz.sub hw

theorem Leading.smul (hz : Leading z d v) (c : ℂ) :
    Leading (fun t => c • z t) d (c • v) := by
  unfold Leading at *
  exact (hz.const_smul c).congr' (Eventually.of_forall fun _ => smul_comm _ _ _)

theorem Leading.unique (hz : Leading z d v) (hw : Leading z d u) : v = u :=
  tendsto_nhds_unique hz hw

theorem Leading.congr (hz : Leading z d v) (h : z =ᶠ[𝓝[≠] 0] w) :
    Leading w d v :=
  Tendsto.congr' (h.mono fun t he => congrArg ((t^(d+2))⁻¹ • ·) he) hz

variable [Fintype ι]

theorem leading_error {Z : Type} [TopologicalSpace Z] {p : Z}
    {g : Z × (ι → ℂ) → ι → ℂ} {y : ℂ → Z}
    (h : g =O[𝓝 (p,0)] (fun q => ‖q.2‖ ^ (d+3)))
    (hy : Tendsto y (𝓝[≠] 0) (𝓝 p)) (hz : Scaled z v) :
    Leading (fun t => g (y t,z t)) d 0 := by
  obtain ⟨C,hC⟩ := h.bound
  have ht := hz.tendsto_zero
  have hlim : Tendsto (fun t : ℂ => ‖t⁻¹ • z t‖ ^ (d+2) * (C * ‖z t‖)) (𝓝[≠] 0) (𝓝 0) := by
    unfold Scaled at hz
    simpa only [norm_zero,mul_zero] using (hz.norm.pow (d+2)).mul (ht.norm.const_mul C)
  apply squeeze_zero_norm' _ hlim
  filter_upwards [(hy.prodMk_nhds ht).eventually hC] with t hb
  have he : ‖g (y t,z t)‖ ≤ C * ‖‖z t‖ ^ (d+3)‖ := hb
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] at he
  rw [norm_smul,norm_inv,norm_pow,norm_smul,norm_inv,mul_pow,← inv_pow]
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) _)).trans_eq ?_
  rw [pow_succ ‖z t‖ (d+2)]
  ring

theorem tendsto_term {b : ℂ → Entries ι d → ℂ} {a : Entries ι d → ℂ}
    (hb : Tendsto b (𝓝[≠] 0) (𝓝 a)) (hz : Tendsto z (𝓝[≠] 0) (𝓝 v)) :
    Tendsto (fun t => Term (b t) (z t)) (𝓝[≠] 0) (𝓝 (Term a v)) := by
  apply tendsto_pi_nhds.mpr
  intro l
  refine tendsto_finsetSum (f := fun k t => coeff (b t) l k * mono k (WithLp.toLp 2 (z t)))
    (indices ι (d+2)) ?_
  intro k hk
  have hc : Tendsto (fun t => coeff (b t) l k) (𝓝[≠] 0) (𝓝 (coeff a l k)) := by
    simp only [coeff,dite_eq_left hk]
    exact tendsto_pi_nhds.mp hb (l,⟨k,hk⟩)
  refine hc.mul ?_
  exact tendsto_finsetProd (f := fun i t => z t i ^ k i) Finset.univ
    (fun i _ => (tendsto_pi_nhds.mp hz i).pow _)

theorem leading_term {b : ℂ → Entries ι d → ℂ} {a : Entries ι d → ℂ}
    (hb : Tendsto b (𝓝[≠] 0) (𝓝 a)) (hz : Scaled z v) :
    Leading (fun t => Term (b t) (z t)) d (Term a v) := by
  apply (tendsto_term hb hz).congr'
  filter_upwards with t
  rw [← inv_pow]
  funext l
  exact block_smul (coeff (b t) l) (d+2) t⁻¹ (WithLp.toLp 2 (z t))

end
end KT3.VectorJet
#print axioms KT3.VectorJet.scaled_line
#print axioms KT3.VectorJet.Scaled.tendsto_zero
#print axioms KT3.VectorJet.Leading.add
#print axioms KT3.VectorJet.Leading.sub
#print axioms KT3.VectorJet.Leading.smul
#print axioms KT3.VectorJet.Leading.unique
#print axioms KT3.VectorJet.Leading.congr
#print axioms KT3.VectorJet.leading_error
#print axioms KT3.VectorJet.tendsto_term
#print axioms KT3.VectorJet.leading_term
