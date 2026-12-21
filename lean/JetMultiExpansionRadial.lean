import ANNS.ChapterIII.HardyParameter
import ANNS.ChapterIII.HardyDiscRegular
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Taylor expansion on transverse rays, with holomorphic remainder -/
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

def radial (f : E × W ι → ℂ) (q : (E × W ι) × ℂ) : ℂ :=
  f (q.1.1,q.2 • q.1.2)

def rest (f : E × W ι → ℂ) (n : ℕ) := ySlope^[n] (radial f)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem term (hp : HasFPowerSeriesAt (fun z => f (x,z)) P 0)
    (v : W ι) (k : ℕ) :
    rest f k ((x,v),0) = block (coefficients P) k v := by
  let u : ℂ →L[ℂ] W ι := (1 : ℂ →L[ℂ] ℂ).smulRight v
  have h := HasFPowerSeriesAt.compContinuousLinearMap (u := u) (x := 0)
    (f := fun z => f (x,z)) (pf := P) (by rwa [map_zero])
  have ht := (h.has_fpower_series_iterate_dslope_fslope k).coeff_zero 1
  rw [← FormalMultilinearSeries.coeff, FormalMultilinearSeries.coeff_iterate_fslope,
    zero_add] at ht
  rw [block_coefficients]
  refine (congrFun (iterate_ySlope_slice k (radial f) (x,v)) 0).trans ?_
  refine ht.symm.trans ?_
  change (P k) (fun _ => (1 : ℂ) • v) = _
  rw [one_smul]

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem radial_eq (hp : HasFPowerSeriesAt (fun z => f (x,z)) P 0)
    (n : ℕ) (v : W ι) (t : ℂ) :
    f (x,t • v) = truncation (coefficients P) (Finset.range n) (t • v) +
      t ^ n * rest f n ((x,v),t) := by
  refine (finite_taylor_identity (radial f) n ((x,v),t)).trans ?_
  refine congrArg (· + t ^ n * rest f n ((x,v),t)) ?_
  apply Finset.sum_congr rfl
  intro k _
  change rest f k ((x,v),0) * t ^ k = _
  rw [term hp,block_smul,mul_comm]

theorem regular_radial (hf : RegularOn K r f) :
    AnalyticOnNhd ℂ (radial f) ((K ×ˢ closedBall 0 1) ×ˢ closedBall 0 r) := by
  rintro ⟨⟨y,v⟩,t⟩ ⟨⟨hy,hv⟩,ht⟩
  have hs : t • v ∈ closedBall (0 : W ι) r := by
    rw [mem_closedBall,dist_zero_right,norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hv)).trans
      (mem_closedBall_zero_iff.mp ht)
  have h : AnalyticAt ℂ (fun q : (E × W ι) × ℂ => q.1.2) ((y,v),t) :=
    analyticAt_snd.comp (f := Prod.fst) analyticAt_fst
  exact (hf (y,t • v) ⟨hy,hs⟩).comp (f := fun q : (E × W ι) × ℂ => (q.1.1,q.2 • q.1.2))
    ((analyticAt_fst.comp (f := Prod.fst) analyticAt_fst).prod (analyticAt_snd.smul h))

theorem regular_rest [FiniteDimensional ℂ E] (hr : 0 ≤ r) (hf : RegularOn K r f) (n : ℕ) :
    AnalyticOnNhd ℂ (rest f n) ((K ×ˢ closedBall 0 1) ×ˢ closedBall 0 r) :=
  ySlope_regular hr (regular_radial hf) n

end
end KT3.NormalExpansion
#print axioms KT3.NormalExpansion.term
#print axioms KT3.NormalExpansion.radial_eq
#print axioms KT3.NormalExpansion.regular_radial
#print axioms KT3.NormalExpansion.regular_rest
