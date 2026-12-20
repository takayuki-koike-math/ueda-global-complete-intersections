import LaurentGluing
import LaurentUpdate
import Mathlib.Algebra.Polynomial.Eval.Degree


/-!
# Turning a formal jet identity into an analytic Laurent remainder

The coefficients of the polynomial may depend analytically on all the
chart coordinates. Divide the finite, cleared numerator in the polynomial
variable before evaluating at the local inverse. This yields a holomorphic
tail across the zero set without a uniform radius for the inverse germs.
-/
namespace KT3.Gluing
open Filter Polynomial
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : E} {w u : E → ℂ} {S T : E → Polynomial ℂ} {b : E → ℕ → ℂ}

/-- Finite polynomial family with a common degree bound and analytic
coefficient germs at p. The polynomials need not have constant degree. -/
structure AnalyticPolynomial (p : E) (S : E → Polynomial ℂ) : Prop where
  bounded : ∃ d : ℕ, ∀ x, (S x).natDegree ≤ d
  regular : ∀ i : ℕ, AnalyticAt ℂ (fun x => (S x).coeff i) p

namespace AnalyticPolynomial

theorem const (p : E) (P : Polynomial ℂ) : AnalyticPolynomial p (fun _ => P) :=
  ⟨⟨P.natDegree,fun _ => le_rfl⟩,fun _ => analyticAt_const⟩

theorem scalar {a : E → ℂ} (ha : AnalyticAt ℂ a p) :
    AnalyticPolynomial p (fun x => C (a x)) := by
  refine ⟨⟨0,fun x => (natDegree_C _).le⟩,fun i => ?_⟩
  simp only [coeff_C]
  split
  · exact ha
  · exact analyticAt_const

theorem add (hS : AnalyticPolynomial p S) (hT : AnalyticPolynomial p T) :
    AnalyticPolynomial p (fun x => S x + T x) := by
  obtain ⟨d,hd⟩ := hS.bounded
  obtain ⟨e,he⟩ := hT.bounded
  refine ⟨⟨max d e,fun x => (natDegree_add_le _ _).trans (max_le_max (hd x) (he x))⟩,?_⟩
  intro i
  simp only [coeff_add]
  exact (hS.regular i).add (hT.regular i)

theorem sub (hS : AnalyticPolynomial p S) (hT : AnalyticPolynomial p T) :
    AnalyticPolynomial p (fun x => S x - T x) := by
  obtain ⟨d,hd⟩ := hS.bounded
  obtain ⟨e,he⟩ := hT.bounded
  refine ⟨⟨max d e,fun x => (natDegree_sub_le _ _).trans (max_le_max (hd x) (he x))⟩,?_⟩
  intro i
  simp only [coeff_sub]
  exact (hS.regular i).sub (hT.regular i)

theorem mul (hS : AnalyticPolynomial p S) (hT : AnalyticPolynomial p T) :
    AnalyticPolynomial p (fun x => S x * T x) := by
  obtain ⟨d,hd⟩ := hS.bounded
  obtain ⟨e,he⟩ := hT.bounded
  refine ⟨⟨d+e,fun x => natDegree_mul_le.trans (Nat.add_le_add (hd x) (he x))⟩,?_⟩
  intro i
  simp only [coeff_mul]
  exact Finset.analyticAt_fun_sum (Finset.antidiagonal i)
    (f := fun k x => (S x).coeff k.1 * (T x).coeff k.2)
    (fun k _ => (hS.regular k.1).mul (hT.regular k.2))

theorem pow (hS : AnalyticPolynomial p S) (n : ℕ) :
    AnalyticPolynomial p (fun x => S x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _ _
  | succ n ih => simp only [pow_succ]; exact ih.mul hS

theorem sum {ι : Type*} (s : Finset ι) {f : ι → E → Polynomial ℂ}
    (hf : ∀ i ∈ s, AnalyticPolynomial p (f i)) :
    AnalyticPolynomial p (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem eval (hS : AnalyticPolynomial p S) (hu : AnalyticAt ℂ u p) :
    AnalyticAt ℂ (fun x => (S x).eval (u x)) p := by
  obtain ⟨d,hd⟩ := hS.bounded
  have he (x : E) := eval_eq_sum_range' (Nat.lt_succ_of_le (hd x)) (u x)
  simp_rw [he]
  exact Finset.analyticAt_fun_sum (Finset.range (d+1))
    (f := fun i x => (S x).coeff i * u x ^ i)
    (fun i _ => (hS.regular i).mul (hu.pow i))

/-- Formal divisibility gives an actual analytic factor after substitution.
The vanishing of low coefficients is only needed as a germ. -/
theorem eval_dvd (hS : AnalyticPolynomial p S) (hu : AnalyticAt ℂ u p)
    {n : ℕ} (hjet : ∀ᶠ x in 𝓝 p, PowerSeries.X ^ n ∣ (S x : PowerSeries ℂ)) :
    ∃ r : E → ℂ, AnalyticAt ℂ r p ∧ ∀ᶠ x in 𝓝 p, (S x).eval (u x) = u x ^ n * r x := by
  obtain ⟨d,hd⟩ := hS.bounded
  let term (i : ℕ) (x : E) := (S x).coeff i * u x ^ (i-n)
  refine ⟨fun x => ∑ i ∈ Finset.range (d+1), term i x,
    Finset.analyticAt_fun_sum (Finset.range (d+1)) (f := term)
      (fun i _ => (hS.regular i).mul (hu.pow (i-n))),?_⟩
  filter_upwards [hjet] with x hx
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (hd x)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold term
  by_cases hi : i < n
  · have hc := PowerSeries.X_pow_dvd_iff.mp hx i hi
    rw [coeff_coe] at hc
    simp [hc]
  rw [mul_left_comm,← pow_add, Nat.add_sub_of_le (le_of_not_gt hi)]

end AnalyticPolynomial

private theorem coe_series_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    ((∑ i ∈ s, f i : Polynomial ℂ) : PowerSeries ℂ) =
      ∑ i ∈ s, (f i : PowerSeries ℂ) :=
  map_sum Polynomial.coeToPowerSeries.ringHom f s

/-- The numerator after multiplying a proposed Laurent formula by w^m. -/
def numerator (m : ℕ) (P : Polynomial ℂ) (a : ℕ → ℂ) : Polynomial ℂ :=
  C ((m:ℂ)⁻¹) * P^m - ∑ i ∈ Finset.range (m+1), C (a i) * (X * P)^i

theorem numerator_coe (m : ℕ) (P : Polynomial ℂ) (a : ℕ → ℂ) :
    (numerator m P a : PowerSeries ℂ) =
      PowerSeries.C ((m:ℂ)⁻¹) * (P : PowerSeries ℂ)^m -
        ∑ i ∈ Finset.range (m+1), PowerSeries.C (a i) *
          (PowerSeries.X * (P : PowerSeries ℂ))^i := by
  simp only [numerator,coe_sub,coe_mul,coe_C,coe_pow,coe_series_sum,coe_X]

theorem analytic_numerator (m : ℕ) (hs : AnalyticPolynomial p S)
    (hb : ∀ i ≤ m, AnalyticAt ℂ (fun x => b x i) p) :
    AnalyticPolynomial p (fun x => numerator m (S x) (b x)) := by
  refine ((AnalyticPolynomial.const p (C ((m : ℂ)⁻¹))).mul (hs.pow m)).sub ?_
  exact AnalyticPolynomial.sum (Finset.range (m+1))
    (f := fun i x => C (b x i) * (X * S x)^i)
    (fun i hi => (AnalyticPolynomial.scalar
      (hb i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))).mul
      (((AnalyticPolynomial.const p X).mul hs).pow i))

theorem numerator_eval (m : ℕ) (P : Polynomial ℂ) (a : ℕ → ℂ) (u : ℂ) :
    (numerator m P a).eval u = (m:ℂ)⁻¹ * (P.eval u)^m -
      ∑ i ∈ Finset.range (m+1), a i * (u * P.eval u)^i := by
  simp only [numerator,eval_sub,eval_mul,eval_C,eval_pow,eval_finsetSum,eval_X]

/-- Cancellation off the divisor. The factor r has been extracted in
the inverse coordinate u. Dividing by P(u)^(m+1) converts back to w. -/
theorem cancel_numerator (m : ℕ) (P : Polynomial ℂ) (a : ℕ → ℂ) {u w r : ℂ}
    (hw : w ≠ 0) (he : w = u * P.eval u)
    (hr : (numerator m P a).eval u = u ^ (m+1) * r) :
    q m u = (∑ i ∈ Finset.range (m+1), a i * w⁻¹ ^ (m-i)) +
      w * (r * (P.eval u)⁻¹ ^ (m+1)) := by
  have hu : u ≠ 0 := left_ne_zero_of_mul (he ▸ hw)
  have hv : P.eval u ≠ 0 := right_ne_zero_of_mul (he ▸ hw)
  rw [numerator_eval,← he] at hr
  apply mul_left_cancel₀ (pow_ne_zero m hw)
  rw [mul_add,Finset.mul_sum]
  have hi : ∀ i ∈ Finset.range (m+1),
      w^m * (a i * w⁻¹ ^ (m-i)) = a i * w^i := by
    intro i hi
    rw [inv_pow_sub₀ hw (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),mul_left_comm,
      mul_inv_cancel_left₀ (pow_ne_zero _ hw)]
  have hq : w^m * q m u = (m:ℂ)⁻¹ * (P.eval u)^m := by
    rw [he,q,mul_pow,inv_pow]
    linear_combination (m:ℂ)⁻¹ * (P.eval u)^m * (mul_inv_cancel₀ (pow_ne_zero m hu))
  have ht : w^m * (w * (r * (P.eval u)⁻¹ ^ (m+1))) = u^(m+1) * r := by
    rw [← mul_assoc,← pow_succ,he,mul_pow,inv_pow]
    linear_combination u^(m+1) * r * (mul_inv_cancel₀ (pow_ne_zero (m+1) hv))
  rw [Finset.sum_congr rfl hi,hq,ht]
  linear_combination hr

/-- Lift the congruence in the variable ξ to an analytic remainder for
w = ξ S(ξ). Low coefficients are indexed from the highest pole to the
constant term. Both the expansion and the remainder are local in p. -/
theorem analytic_tail (m : ℕ) (hs : AnalyticPolynomial p S)
    (hs0 : (S p).coeff 0 ≠ 0) (hu : AnalyticAt ℂ u p) (h0 : u p = 0)
    (hw : ∀ᶠ x in 𝓝 p, w x = u x * (S x).eval (u x))
    (hb : ∀ i ≤ m, AnalyticAt ℂ (fun x => b x i) p)
    (hjet : ∀ᶠ x in 𝓝 p, PowerSeries.X ^ (m+1) ∣
      PowerSeries.C ((m:ℂ)⁻¹) * (S x : PowerSeries ℂ)^m -
        ∑ i ∈ Finset.range (m+1), PowerSeries.C (b x i) *
          (PowerSeries.X * (S x : PowerSeries ℂ))^i) :
    ∃ R : E → ℂ, AnalyticAt ℂ R p ∧ ∀ᶠ x in 𝓝 p, w x ≠ 0 →
      q m (u x) = (∑ i ∈ Finset.range (m+1), b x i * (w x)⁻¹ ^ (m-i)) + w x * R x := by
  have hj : ∀ᶠ x in 𝓝 p, PowerSeries.X ^ (m+1) ∣ (numerator m (S x) (b x) : PowerSeries ℂ) := by
    simp only [numerator_coe]
    exact hjet
  obtain ⟨r,hr,he⟩ := (analytic_numerator m hs hb).eval_dvd hu hj
  have hn : (S p).eval (u p) ≠ 0 := by rwa [h0,← coeff_zero_eq_eval_zero]
  refine ⟨fun x => r x * ((S x).eval (u x))⁻¹ ^ (m+1),
    hr.mul (((hs.eval hu).inv hn).pow (m+1)), ?_⟩
  filter_upwards [hw,he] with x heq hx
  exact fun hnw => cancel_numerator m (S x) (b x) hnw heq hx

/-- Finite polynomial for the inverse coordinate at a given stage.
With k = m the last term is F_m; with k = m+1 it is F_{m+1}. -/
def changePoly (k : ℕ) (f : ℕ → ℂ) : Polynomial ℂ :=
  1 + ∑ i ∈ Finset.Ico 1 k, C (f i) * X^i

theorem changePoly_coe (k : ℕ) (f : ℕ → ℂ) :
    (changePoly k f : PowerSeries ℂ) = 1 + KT3.Laurent.previous f k := by
  simp only [changePoly,KT3.Laurent.previous,coe_add,coe_one,coe_series_sum,coe_mul,coe_C,
    coe_pow,coe_X]

theorem changePoly_zero (k : ℕ) (f : ℕ → ℂ) : (changePoly k f).coeff 0 = 1 := by
  rw [← coeff_coe, changePoly_coe, map_add, KT3.Laurent.previous_zero]
  simp

theorem changePoly_eval (k : ℕ) (f : ℕ → ℂ) (z : ℂ) :
    (changePoly k f).eval z = 1 + ∑ i ∈ Finset.Ico 1 k, f i * z^i := by
  simp only [changePoly,eval_add,eval_one,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]

theorem analytic_changePoly {k : ℕ} {f : E → ℕ → ℂ}
    (hf : ∀ i ∈ Finset.Ico 1 k, AnalyticAt ℂ (fun x => f x i) p) :
    AnalyticPolynomial p (fun x => changePoly k (f x)) := by
  refine (AnalyticPolynomial.const p 1).add ?_
  exact AnalyticPolynomial.sum (Finset.Ico 1 k)
    (f := fun i x => C (f x i) * X^i)
    (fun i hi => (AnalyticPolynomial.scalar (hf i hi)).mul (AnalyticPolynomial.const p (X^i)))


section Coefficients

open KT3.Laurent

variable {k : ℕ} {f : E → ℕ → ℂ}

/-- Regularity of each coefficient in (4.4) in the base parameters. -/
theorem analytic_principalCoeff (hf : ∀ i ∈ Finset.Ico 1 k, AnalyticAt ℂ (fun x => f x i) p)
    (m l : ℕ) :
    AnalyticAt ℂ (fun x => principalCoeff (previous (f x) k) m l) p := by
  have h := ((analytic_changePoly hf).pow l).regular (m-l)
  simp only [← coeff_coe,coe_pow,changePoly_coe] at h
  exact analyticAt_const.mul h

theorem analytic_logTerm (hf : ∀ i ∈ Finset.Ico 1 k, AnalyticAt ℂ (fun x => f x i) p)
    (m l : ℕ) :
    AnalyticAt ℂ (fun x => logTerm (previous (f x) k) m l) p := by
  have h := (((analytic_changePoly hf).sub (AnalyticPolynomial.const p 1)).pow l).regular m
  simp only [← coeff_coe,coe_pow,coe_sub,coe_one,changePoly_coe,add_sub_cancel_left] at h
  exact analyticAt_const.mul h

/-- Regularity of the logarithmic coefficient in (4.5). -/
theorem analytic_constantTerm (hf : ∀ i ∈ Finset.Ico 1 k, AnalyticAt ℂ (fun x => f x i) p)
    (m : ℕ) :
    AnalyticAt ℂ (fun x => constantTerm (previous (f x) k) m) p :=
  Finset.analyticAt_fun_sum (Finset.Icc 1 m)
    (f := fun l x => logTerm (previous (f x) k) m l)
    (fun l _ => analytic_logTerm hf m l)

theorem analytic_known (hf : ∀ i ∈ Finset.Ico 1 k, AnalyticAt ℂ (fun x => f x i) p)
    (m : ℕ) :
    AnalyticAt ℂ (fun x => known (previous (f x) k) m) p :=
  Finset.analyticAt_fun_sum (Finset.Icc 2 m)
    (f := fun l x => logTerm (previous (f x) k) m l)
    (fun l _ => analytic_logTerm hf m l)

end Coefficients

/-- Analytic form of the finite-jet step, with the truncation order k
independent of the pole order m. In particular this applies to both the
uncorrected and the corrected inverse in Lemma 4.2. -/
theorem previous_tail (m k : ℕ) {f : E → ℕ → ℂ}
    (hf : ∀ i ∈ Finset.Ico 1 k, AnalyticAt ℂ (fun x => f x i) p)
    (hu : AnalyticAt ℂ u p) (h0 : u p = 0)
    (hw : ∀ᶠ x in 𝓝 p, w x = u x * (1 + ∑ i ∈ Finset.Ico 1 k, f x i * u x ^ i))
    (hb : ∀ i ≤ m, AnalyticAt ℂ (fun x => b x i) p)
    (hjet : ∀ᶠ x in 𝓝 p, PowerSeries.X ^ (m+1) ∣
      PowerSeries.C ((m:ℂ)⁻¹) * (1 + KT3.Laurent.previous (f x) k)^m -
        ∑ i ∈ Finset.range (m+1), PowerSeries.C (b x i) *
          (PowerSeries.X * (1 + KT3.Laurent.previous (f x) k))^i) :
    ∃ R : E → ℂ, AnalyticAt ℂ R p ∧ ∀ᶠ x in 𝓝 p, w x ≠ 0 →
      q m (u x) = (∑ i ∈ Finset.range (m+1), b x i * (w x)⁻¹ ^ (m-i)) + w x * R x := by
  apply analytic_tail m (analytic_changePoly hf) _ hu h0 _ hb _
  · rw [changePoly_zero]; exact one_ne_zero
  · simp only [changePoly_eval]; exact hw
  · simp only [changePoly_coe]; exact hjet

end
end KT3.Gluing

#print axioms KT3.Gluing.AnalyticPolynomial.eval_dvd
#print axioms KT3.Gluing.cancel_numerator
#print axioms KT3.Gluing.analytic_tail
#print axioms KT3.Gluing.analytic_changePoly
#print axioms KT3.Gluing.changePoly_coe
#print axioms KT3.Gluing.previous_tail
#print axioms KT3.Gluing.analytic_principalCoeff
#print axioms KT3.Gluing.analytic_constantTerm
#print axioms KT3.Gluing.analytic_known