import JetMultiExpansionRadial

/-! # Uniform finite-order Taylor bound in the normal norm -/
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

/-- Use the same power series for all truncations at each fixed base point.
The value off the domain of analyticity is immaterial. -/
def series (f : E × W ι → ℂ) (y : E) : FormalMultilinearSeries ℂ (W ι) ℂ :=
  if h : AnalyticAt ℂ (fun z => f (y,z)) 0 then h.choose else 0

def normalCoeff (f : E × W ι → ℂ) (y : E) := coefficients (series f y)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem has_series (h : AnalyticAt ℂ (fun z => f (x,z)) 0) :
    HasFPowerSeriesAt (fun z => f (x,z)) (series f x) 0 := by
  rw [series,dite_eq_left h]
  exact h.choose_spec

theorem normalize (z : W ι) :
    ∃ v ∈ closedBall (0 : W ι) 1, (‖z‖ : ℂ) • v = z := by
  by_cases h : z = 0
  · exact ⟨0,mem_closedBall_self zero_le_one,by rw [smul_zero,h]⟩
  have ht : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  refine ⟨(‖z‖ : ℂ)⁻¹ • z,?_,smul_inv_smul₀ ht _⟩
  rw [mem_closedBall,dist_zero_right,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

variable [FiniteDimensional ℂ E]

theorem remainder (hK : IsCompact K) (hr : 0 ≤ r) (hf : RegularOn K r f) (n : ℕ) :
    ∃ C : ℝ, ∀ y ∈ K, ∀ z : W ι, ‖z‖ ≤ r →
      ‖f (y,z) - truncation (normalCoeff f y) (Finset.range n) z‖ ≤ C * ‖z‖ ^ n := by
  have hc := (hK.prod (isCompact_closedBall (0 : W ι) 1)).prod (isCompact_closedBall (0 : ℂ) r)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (regular_rest hr hf n).continuousOn
  refine ⟨C,?_⟩
  intro y hy z hz
  have hp := has_series (f := f) (x := y) (slice_regular hf hy 0 (mem_closedBall_self hr))
  obtain ⟨v,hv,hzv⟩ := normalize z
  have he := radial_eq hp n v (‖z‖ : ℂ)
  rw [hzv] at he
  have ht : ‖(‖z‖ : ℂ)‖ = ‖z‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  rw [normalCoeff,he,add_sub_cancel_left,norm_mul,norm_pow,ht,mul_comm]
  exact mul_le_mul_of_nonneg_right (hC ((y,v),(‖z‖ : ℂ))
    ⟨⟨hy,hv⟩,mem_closedBall_zero_iff.mpr (ht.trans_le hz)⟩) (pow_nonneg (norm_nonneg _) _)

omit [FiniteDimensional ℂ E] in
theorem regular_box (hf : AnalyticAt ℂ f (x,0)) :
    ∃ r : ℝ, 0 < r ∧ RegularOn (closedBall x r) r f := by
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp hf.eventually_analyticAt
  refine ⟨r,hr,fun p hp => h ?_⟩
  rw [mem_closedBall,Prod.dist_eq]
  exact max_le hp.1 hp.2

theorem remainder_germ (hf : AnalyticAt ℂ f (x,0)) (n : ℕ) :
    (fun p => f p - truncation (normalCoeff f p.1) (Finset.range n) p.2)
      =O[𝓝 (x,(0 : W ι))] (fun p => ‖p.2‖ ^ n) := by
  obtain ⟨r,hr,h⟩ := regular_box hf
  obtain ⟨C,hC⟩ := remainder (isCompact_closedBall x r) hr.le h n
  refine IsBigO.of_bound C ?_
  filter_upwards [closedBall_mem_nhds (x,0) hr] with p hp
  rw [mem_closedBall,Prod.dist_eq,dist_zero_right] at hp
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact hC p.1 (max_le_iff.mp hp).1 p.2 (max_le_iff.mp hp).2

theorem normalCoeff_analytic [Nonempty ι] (hf : AnalyticAt ℂ f (x,0)) (a : ι → ℕ) :
    AnalyticAt ℂ (fun y => normalCoeff f y a) x := by
  obtain ⟨r,hr,h⟩ := regular_box hf
  let : CompactSpace (closedBall x r) := isCompact_iff_compactSpace.mp (isCompact_closedBall x r)
  obtain ⟨c,hc,he⟩ := analytic_coefficients hr h
  apply (hc a x (mem_closedBall_self hr.le)).congr
  filter_upwards [closedBall_mem_nhds x hr] with y hy
  exact congrFun (he y hy _ (has_series (f := f) (x := y)
    (slice_regular h hy 0 (mem_closedBall_self hr.le)))) a

end
end KT3.NormalExpansion
#print axioms KT3.NormalExpansion.has_series
#print axioms KT3.NormalExpansion.normalize
#print axioms KT3.NormalExpansion.remainder
#print axioms KT3.NormalExpansion.regular_box
#print axioms KT3.NormalExpansion.remainder_germ
#print axioms KT3.NormalExpansion.normalCoeff_analytic
