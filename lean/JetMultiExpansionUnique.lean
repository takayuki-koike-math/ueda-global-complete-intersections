import JetMultiExpansion

/-! # Uniqueness of all coefficients from remainder estimates in the normal variable -/
open Filter Set Metric Asymptotics
open scoped Topology Classical
open ANNS.ChapterIII.Hardy Oka.Preparation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace KT3.NormalExpansion
noncomputable section
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E × W ι → ℂ} {x : E} {r : ℝ} {K : Set E}
    {P : FormalMultilinearSeries ℂ (W ι) ℂ}

open JetEquations
variable [Nonempty ι]

theorem homogeneous_unique {d : ℕ} {a b : Entries ι d → ℂ}
    (h : ∀ l, (fun z => homogeneous a l z - homogeneous b l z)
      =O[𝓝 0] (fun z => ‖z‖ ^ (d+3))) :
    a = b := by
  apply homogeneous_injective
  funext l v
  obtain ⟨C,hC⟩ := (h l).bound
  have ht : Tendsto (fun t : ℂ => t • v) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℂ)) (𝓝 0)).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))).smul_const v
  have hlim : Tendsto (fun t : ℂ => ‖t‖ * (C * ‖v‖ ^ (d+3))) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (((tendsto_id : Tendsto id (𝓝 (0 : ℂ)) (𝓝 0)).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))).norm.mul_const (C * ‖v‖ ^ (d+3)))
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto hlim
  filter_upwards [ht.eventually hC,self_mem_nhdsWithin] with t h1 h2
  have hne : t ≠ 0 := h2
  rw [homogeneous,homogeneous,block_smul,block_smul,← mul_sub,norm_mul,norm_pow,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),norm_smul,mul_pow] at h1
  apply le_of_mul_le_mul_left _ (pow_pos (norm_pos_iff.mpr hne) (d+2))
  refine h1.trans_eq ?_
  rw [pow_succ ‖t‖ (d+2)]
  ring

/-- A sequence giving all the finite approximations at a single base
point is determined, even without a holomorphic extension of the coefficients. -/
theorem coefficient_unique {F G : ∀ d, Entries ι d → ℂ}
    {a : W ι → ι → ℂ}
    (hf : ∀ m l, (fun z => a z l - ∑ d ∈ Finset.range m, homogeneous (F d) l z)
      =O[𝓝 0] (fun z => ‖z‖ ^ (m+2)))
    (hg : ∀ m l, (fun z => a z l - ∑ d ∈ Finset.range m, homogeneous (G d) l z)
      =O[𝓝 0] (fun z => ‖z‖ ^ (m+2))) :
    F = G := by
  funext d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    apply homogeneous_unique
    intro l
    refine ((hg (d+1) l).sub (hf (d+1) l)).congr' ?_ EventuallyEq.rfl
    filter_upwards with z
    have h : ∑ e ∈ Finset.range d, homogeneous (F e) l z =
        ∑ e ∈ Finset.range d, homogeneous (G e) l z :=
      Finset.sum_congr rfl fun e he => by rw [ih e (Finset.mem_range.mp he)]
    simp only [Finset.sum_range_succ,h]
    abel

theorem unique_expansion [FiniteDimensional ℂ E] {g : E × W ι → ι → ℂ}
    (hg : ∀ l, AnalyticAt ℂ (fun p => g p l) (x,0))
    (hz : ∀ᶠ y in 𝓝 x, ∀ l, g (y,0) l = 0 ∧ fderiv ℂ (fun z => g (y,z) l) 0 = 0)
    (F : ∀ d, Entries ι d → ℂ)
    (hf : ∀ m l, (fun z => g (x,z) l - ∑ d ∈ Finset.range m, homogeneous (F d) l z)
      =O[𝓝 0] (fun z => ‖z‖ ^ (m+2))) :
    F = terms g x := by
  apply coefficient_unique (a := fun z => g (x,z)) hf
  intro m l
  exact (expansion_zero hg hz m l).comp_tendsto
    (show Tendsto (fun z => (x,z)) (𝓝 (0 : W ι)) (𝓝 (x,0)) from
      tendsto_const_nhds.prodMk_nhds tendsto_id)

end
end KT3.NormalExpansion
#print axioms KT3.NormalExpansion.homogeneous_unique
#print axioms KT3.NormalExpansion.coefficient_unique
#print axioms KT3.NormalExpansion.unique_expansion
