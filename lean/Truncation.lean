import Lemma42

/-!
# Agreement of the analytic inverse with finite inverses (§4.3)

The index selecting the coefficients can vary with the base point. Only
the finitely many coefficients occurring in the finite inverse have to
be analytic here.
-/

namespace KT3.Laurent
open Filter Asymptotics
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E]
  {J : Type} {f : J → ℕ → ℂ} {C ρ : ℝ} {p : E} {u v w : E → ℂ} {m : ℕ}

/-- The estimate is uniform in the coefficient index. The constant and the
neighborhood are independent of the map selecting that index. -/
theorem UniformEstimate.tail_bound (h : UniformEstimate f C ρ)
    (hC : 0 < C) (hρ : 0 < ρ) (hu : ContinuousAt u p) (h0 : u p = 0) (m : ℕ) :
    ∃ K : ℝ, ∀ᶠ x in 𝓝 p, ∀ j : J,
      ‖(∑' n : ℕ, f j (n+1) * u x ^ (n+2)) -
        ∑ n ∈ Finset.range m, f j (n+1) * u x ^ (n+2)‖ ≤ K * ‖u x‖ ^ (m+2) := by
  obtain ⟨A,D,hA,hD,hb⟩ := h.exponential_bound hC hρ
  let L (n : ℕ) := A * D^(m+1) * (1/2:ℝ)^n
  have hs : Summable L := (summable_geometric_of_lt_one
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).mul_left _
  have ht : Tendsto (fun x => D * ‖u x‖) (𝓝 p) (𝓝 (D * ‖u p‖)) :=
    tendsto_const_nhds.mul hu.norm
  have hd : ∀ᶠ x in 𝓝 p, D * ‖u x‖ < (1/2 : ℝ) :=
    ht.eventually (gt_mem_nhds (by norm_num [h0]))
  refine ⟨∑' n, L n, ?_⟩
  filter_upwards [hd] with x hx
  intro j
  let t (n : ℕ) := f j (n+1) * u x ^ (n+2)
  have hb' (n : ℕ) : ‖t (n+m)‖ ≤ L n * ‖u x‖ ^ (m+2) := by
    unfold t
    rw [norm_mul, norm_pow]
    calc
      _ ≤ A * D^(n+m+1) * ‖u x‖^(n+m+2) :=
        mul_le_mul_of_nonneg_right (hb _ (by omega) j) (by positivity)
      _ = A * D^(m+1) * (D * ‖u x‖)^n * ‖u x‖^(m+2) := by
        rw [Nat.add_assoc n m 1, Nat.add_assoc n m 2, pow_add D n, pow_add ‖u x‖ n, mul_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hx.le _) (by positivity)) (by positivity)
  have hsum := hs.mul_right (‖u x‖^(m+2))
  have htail : Summable (fun n => t (n+m)) := Summable.of_norm_bounded hsum hb'
  have hall : Summable t := (summable_nat_add_iff m).mp htail
  change ‖(∑' n, t n) - ∑ n ∈ Finset.range m, t n‖ ≤ _
  rw [← hall.sum_add_tsum_nat_add m, add_sub_cancel_left, ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm htail.norm).trans (htail.norm.tsum_le_tsum hb' hsum)

private def partialMap (F : ℕ → ℂ) (m : ℕ) (z : ℂ) :=
  z + ∑ n ∈ Finset.range m, F (n+1) * z^(n+2)

private theorem partialMap_eq (F : ℕ → ℂ) (m : ℕ) (z : ℂ) :
    partialMap F m z = z * (1 + ∑ i ∈ Finset.Ico 1 (m+1), F i * z ^ i) := by
  rw [partialMap, mul_add, mul_one, Finset.mul_sum, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_comm 1 i, pow_succ z (i+1)]
  ring

private def slope (F : ℕ → ℂ) (m : ℕ) (z y : ℂ) :=
  1 + ∑ n ∈ Finset.range m, F (n+1) *
    ∑ i ∈ Finset.range (n+2), z ^ i * y ^ (n+2-1-i)

private theorem slope_mul (F : ℕ → ℂ) (m : ℕ) (z y : ℂ) :
    slope F m z y * (z-y) = partialMap F m z - partialMap F m y := by
  rw [slope, add_mul, one_mul, Finset.sum_mul, partialMap, partialMap, add_sub_add_comm,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, geom_sum₂_mul, mul_sub]

private theorem slope_zero (F : ℕ → ℂ) (m : ℕ) : slope F m 0 0 = 1 := by
  unfold slope
  suffices (∑ n ∈ Finset.range m, F (n+1) *
      ∑ i ∈ Finset.range (n+2), (0:ℂ) ^ i * 0 ^ (n+2-1-i)) = 0 by rw [this, add_zero]
  refine Finset.sum_eq_zero fun n _ => ?_
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun i _ => ?_
  cases i <;> simp

variable [NormedSpace ℂ E]

private theorem analytic_slope (index : E → J) (hu : AnalyticAt ℂ u p)
    (hfin : FiniteInverse p (m+1) (fun x => f (index x)) w v) :
    AnalyticAt ℂ (fun x => slope (f (index x)) m (u x) (v x)) p := by
  unfold slope
  refine analyticAt_const.add (Finset.analyticAt_fun_sum (Finset.range m)
    (f := fun n x => f (index x) (n+1) *
      ∑ i ∈ Finset.range (n+2), u x ^ i * v x ^ (n+2-1-i)) ?_)
  intro n hn
  have hi : n+1 ∈ Finset.Ico 1 (m+1) := by
    simp only [Finset.mem_range, Finset.mem_Ico] at *
    omega
  refine (hfin.coeff (n+1) hi).mul (Finset.analyticAt_fun_sum (Finset.range (n+2))
    (f := fun i x => u x ^ i * v x ^ (n+2-1-i)) ?_)
  exact fun i _ => (hu.pow i).mul (hfin.regular.pow _)

/-- Measuring the error in the inverse coordinate keeps its transverse order. -/
theorem UniformEstimate.inverse_sub_finite_pow (h : UniformEstimate f C ρ)
    (hC : 0 < C) (hρ : 0 < ρ) (index : E → J) (hu : AnalyticAt ℂ u p) (h0 : u p = 0)
    (heq : ∀ᶠ x in 𝓝 p, u x + (∑' n : ℕ, f (index x) (n+1) * u x ^ (n+2)) = w x)
    (hfin : FiniteInverse p (m+1) (fun x => f (index x)) w v) :
    (fun x => u x - v x) =O[𝓝 p] (fun x => u x^(m+2)) := by
  let G x := slope (f (index x)) m (u x) (v x)
  have hG : ContinuousAt G p := (analytic_slope index hu hfin).continuousAt
  have hG0 : G p = 1 := by simp only [G, h0, hfin.zero, slope_zero]
  have hG' : ∀ᶠ x in 𝓝 p, (1/2 : ℝ) < ‖G x‖ :=
    hG.norm.eventually (lt_mem_nhds (by norm_num [hG0]))
  obtain ⟨K,ht⟩ := h.tail_bound hC hρ hu.continuousAt h0 m
  refine IsBigO.of_bound (2*K) ?_
  filter_upwards [hG', ht, heq, hfin.equation] with x hx htx hex hfx
  have hdiff : G x * (u x - v x) = -((∑' n : ℕ, f (index x) (n+1) * u x ^ (n+2)) -
      ∑ n ∈ Finset.range m, f (index x) (n+1) * u x ^ (n+2)) := by
    unfold G
    rw [slope_mul, partialMap_eq _ _ (v x), ← hfx, ← hex, partialMap]
    ring
  have hb := htx (index x)
  rw [← norm_neg, ← hdiff, norm_mul] at hb
  have hhalf := (mul_le_mul_of_nonneg_right hx.le (norm_nonneg (u x-v x))).trans hb
  rw [norm_pow]
  linarith

/-- A solution of the convergent equation agrees with the stage m inverse
to order m+1 at the base point, including m = 0. -/
theorem UniformEstimate.inverse_sub_finite (h : UniformEstimate f C ρ)
    (hC : 0 < C) (hρ : 0 < ρ) (index : E → J) (hu : AnalyticAt ℂ u p) (h0 : u p = 0)
    (heq : ∀ᶠ x in 𝓝 p, u x + (∑' n : ℕ, f (index x) (n+1) * u x ^ (n+2)) = w x)
    (hfin : FiniteInverse p (m+1) (fun x => f (index x)) w v) :
    (fun x => u x - v x) =O[𝓝 p] (fun x => ‖x-p‖^(m+2)) := by
  have huO : u =O[𝓝 p] (fun x => ‖x-p‖) := by
    simpa [h0] using hu.differentiableAt.isBigO_sub.norm_right
  exact (h.inverse_sub_finite_pow hC hρ index hu h0 heq hfin).trans (huO.pow (m+2))

end
end KT3.Laurent

#print axioms KT3.Laurent.UniformEstimate.tail_bound
#print axioms KT3.Laurent.UniformEstimate.inverse_sub_finite_pow
#print axioms KT3.Laurent.UniformEstimate.inverse_sub_finite
