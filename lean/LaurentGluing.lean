import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace KT3.Gluing
open Asymptotics Filter
open scoped Topology
noncomputable section
/-!
# Gluing negative powers of normalized defining functions

The reciprocal power calculation has an exact factorization in terms of the
two regular ratios w/u and w/v. We give both a filter formulation (for norm
estimates) and a holomorphic formulation (for actual divisibility). The
latter only asserts equality off the divisor, since the Laurent polynomials
are not naturally evaluated on the divisor.
-/

/-- The normalization of the negative power used in the correction step. -/
def q (m : ℕ) (z : ℂ) : ℂ := (m : ℂ)⁻¹ * z⁻¹ ^ m

/-- Polynomial in the two regular ratios. Its value at a = b = 1 is -m. -/
def divided (m : ℕ) (a b : ℂ) : ℂ :=
  -(a * b) * ∑ i ∈ Finset.range m, b ^ i * a ^ (m - 1 - i)

@[simp] theorem divided_one (m : ℕ) : divided m 1 1 = -(m : ℂ) := by
  simp [divided]

/-- Clearing the poles costs exactly m+1 powers of the common coordinate.
The two relations for w are in the direction provided by the inverse series. -/
theorem reciprocal_difference (m : ℕ) {u v w a b : ℂ}
    (hw : w ≠ 0) (hu : w = u * a) (hv : w = v * b) :
    v⁻¹ ^ m - u⁻¹ ^ m = (v-u) * w⁻¹ ^ (m+1) * divided m a b := by
  have hu' : u⁻¹ = w⁻¹ * a := by
    rw [hu,mul_inv, mul_assoc,inv_mul_cancel₀ (right_ne_zero_of_mul (hu ▸ hw)),mul_one]
  have hv' : v⁻¹ = w⁻¹ * b := by
    rw [hv,mul_inv, mul_assoc,inv_mul_cancel₀ (right_ne_zero_of_mul (hv ▸ hw)),mul_one]
  have hab : w * (b-a) = -(v-u) * (a*b) := by
    linear_combination b * hu - a * hv
  have hba : b-a = w⁻¹ * (-(v-u) * (a*b)) := by rw [← hab, inv_mul_cancel_left₀ hw]
  rw [hu',hv',mul_pow,mul_pow,← mul_sub,← geom_sum₂_mul,hba,pow_succ,divided]
  ring

/-- Exact order-one remainder when the finite flatness error is divisible by
w^(m+2). There is no assertion about the value of a pole at w = 0. -/
theorem q_difference (m : ℕ) {u v w a b e : ℂ}
    (hw : w ≠ 0) (hu : w = u * a) (hv : w = v * b)
    (he : v-u = w^(m+2) * e) :
    q m v - q m u = w * ((m : ℂ)⁻¹ * e * divided m a b) := by
  rw [q,q,← mul_sub,reciprocal_difference m hw hu hv,he,inv_pow]
  calc
    _ = w * ((m : ℂ)⁻¹ * e * divided m a b) * (w^(m+1) * (w^(m+1))⁻¹) := by
      rw [pow_succ w (m+1)]
      ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hw),mul_one]

section Norms

variable {X : Type*} {l : Filter X} {w u v : X → ℂ}

private theorem eventual_eq_of_domination {f g : X → ℂ} (h : f =O[l] g) :
    ∀ᶠ x in l, g x = 0 → f x = 0 := by
  obtain ⟨c,hc⟩ := h.bound
  filter_upwards [hc] with x hx h0
  simpa [h0] using hx

private theorem ratio_bound (h : w =O[l] u) :
    (fun x => w x / u x) =O[l] fun _ => (1:ℂ) := by
  obtain ⟨c,hc⟩ := h.bound
  refine IsBigO.of_bound (max 0 c) ?_
  filter_upwards [hc] with x hx
  rw [norm_div,norm_one,mul_one]
  by_cases hu : u x = 0
  · simp [hu]
  exact (div_le_iff₀ (norm_pos_iff.mpr hu)).mpr
    (hx.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

private theorem divided_bound (m : ℕ) {a b : X → ℂ}
    (ha : a =O[l] fun _ => (1:ℂ)) (hb : b =O[l] fun _ => (1:ℂ)) :
    (fun x => divided m (a x) (b x)) =O[l] fun _ => (1:ℂ) := by
  let f (i : ℕ) (x : X) := b x ^ i * a x ^ (m-1-i)
  have hf (i : ℕ) (_ : i ∈ Finset.range m) : f i =O[l] fun _ => (1:ℂ) := by
    simpa only [f,one_pow,mul_one] using (hb.pow i).mul (ha.pow (m-1-i))
  have hs := IsBigO.sum hf
  simpa only [divided,neg_mul,one_mul,Finset.sum_apply,f] using ((ha.mul hb).mul hs).neg_left

/-- Finite flatness implies first-order agreement of reciprocal powers.
It is enough that the reference coordinate be dominated by each defining
function. No lower bound on the reference coordinate is required. -/
theorem inverse_pow_isBigO (m : ℕ) (hu : w =O[l] u) (hv : w =O[l] v)
    (he : (fun x => v x - u x) =O[l] fun x => w x ^ (m+2)) :
    (fun x => (v x)⁻¹ ^ m - (u x)⁻¹ ^ m) =O[l] w := by
  have h := (he.mul (isBigO_refl (fun x => (w x)⁻¹ ^ (m+1)) l)).mul
    (divided_bound m (ratio_bound hu) (ratio_bound hv))
  refine h.congr' ?_ ?_
  · filter_upwards [eventual_eq_of_domination hu,eventual_eq_of_domination hv,
      eventual_eq_of_domination he] with x hux hvx hex
    by_cases hw : w x = 0
    · have h0 : v x - u x = 0 := hex (by simp [hw])
      simp [sub_eq_zero.mp h0]
    exact (reciprocal_difference m hw (mul_div_cancel₀ _ (mt hux hw)).symm
      (mul_div_cancel₀ _ (mt hvx hw)).symm).symm
  · filter_upwards with x
    by_cases hw : w x = 0
    · simp [hw]
    rw [mul_one,inv_pow,pow_succ (w x) (m+1),mul_comm _ (w x),mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hw),mul_one]

/-- The local inverse equation w = u A with A continuous at the base point
implies the comparison required by the norm estimate. -/
theorem isBigO_of_ratio {A : X → ℂ} {a : ℂ}
    (hA : Tendsto A l (𝓝 a)) (h : ∀ᶠ x in l, w x = u x * A x) : w =O[l] u := by
  have hb := (isBigO_refl u l).mul (hA.isBigO_one ℂ)
  refine hb.congr' ?_ ?_
  · exact h.mono fun _ hx => hx.symm
  · exact Eventually.of_forall fun _ => mul_one _

theorem q_mul (m : ℕ) (t z : ℂ) : q m (t*z) = t⁻¹ ^ m * q m z := by
  rw [q,q,mul_inv,mul_pow]
  ring

/-- Finite flatness for t u_k and u_j. -/
theorem q_isBigO (m : ℕ) (t : ℂ) (hu : w =O[l] u) (hv : w =O[l] fun x => t * v x)
    (he : (fun x => t * v x - u x) =O[l] fun x => w x ^ (m+2)) :
    (fun x => t⁻¹ ^ m * q m (v x) - q m (u x)) =O[l] w := by
  have hg := (inverse_pow_isBigO m hu hv he).const_mul_left (m : ℂ)⁻¹
  refine hg.congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
  dsimp only
  rw [← q_mul, q, q,mul_sub]

/-- Equation (4.6) in norm form. Take Q_j = P_j + c_j and similarly in k.
Each discarded remainder is measured in its own chart. -/
theorem glue_isBigO (m : ℕ) (t : ℂ) {wk Qj Qk : X → ℂ}
    (hu : w =O[l] u) (hv : w =O[l] fun x => t * v x) (hwk : wk =O[l] w)
    (he : (fun x => t * v x - u x) =O[l] fun x => w x ^ (m+2))
    (hj : (fun x => q m (u x) - Qj x) =O[l] w)
    (hk : (fun x => q m (v x) - Qk x) =O[l] wk) :
    (fun x => t⁻¹ ^ m * Qk x - Qj x) =O[l] w := by
  have hg := ((q_isBigO m t hu hv he).sub
    ((hk.trans hwk).const_mul_left (t⁻¹ ^ m))).add hj
  refine hg.congr' (Eventually.of_forall fun x => ?_) EventuallyEq.rfl
  ring

end Norms

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : E} {w u v A B e : E → ℂ}

theorem analytic_divided (m : ℕ) (ha : AnalyticAt ℂ A p) (hb : AnalyticAt ℂ B p) :
    AnalyticAt ℂ (fun x => divided m (A x) (B x)) p := by
  unfold divided
  exact (ha.mul hb).neg.mul (Finset.analyticAt_fun_sum (Finset.range m)
    (f := fun i x => B x ^ i * A x ^ (m-1-i))
    (fun i _ => (hb.pow i).mul (ha.pow _)))

/-- The factor for the second defining function follows from finite flatness
and the factor in the first chart, without a second nonvanishing assumption. -/
theorem second_ratio (m : ℕ) (hw : AnalyticAt ℂ w p) (h0 : w p = 0)
    (ha : AnalyticAt ℂ A p) (he : AnalyticAt ℂ e p)
    (hu : ∀ᶠ x in 𝓝 p, w x = u x * A x)
    (hflat : ∀ᶠ x in 𝓝 p, v x - u x = w x ^ (m+2) * e x) :
    ∃ B : E → ℂ, AnalyticAt ℂ B p ∧ B p = A p ∧
      ∀ᶠ x in 𝓝 p, w x = v x * B x := by
  let D (x : E) := 1 + A x * w x ^ (m+1) * e x
  have hd : AnalyticAt ℂ D p := analyticAt_const.add ((ha.mul (hw.pow _)).mul he)
  have hd1 : D p = 1 := by simp [D,h0]
  have hn : D p ≠ 0 := by rw [hd1]; exact one_ne_zero
  refine ⟨fun x => A x * (D x)⁻¹,ha.mul (hd.inv hn), by simp [hd1],?_⟩
  filter_upwards [hu,hflat,hd.continuousAt.eventually_ne hn] with x hx hf hxD
  have hv : v x = u x * D x := by
    rw [sub_eq_iff_eq_add.mp hf,pow_succ (w x) (m+1)]
    unfold D
    linear_combination (w x ^ (m+1) * e x) * hx
  rw [hv,← mul_assoc, mul_right_comm (u x) (D x), mul_assoc, mul_inv_cancel₀ hxD, mul_one]
  exact hx

/-- The normalized negative powers differ by w times an analytic germ.
Only w/u is taken as input. On the divisor, Lean's value of the reciprocal
at 0 has no geometric meaning, so the identity is stated off the divisor. -/
theorem q_holomorphic_difference (m : ℕ) (hw : AnalyticAt ℂ w p) (h0 : w p = 0)
    (ha : AnalyticAt ℂ A p) (he : AnalyticAt ℂ e p)
    (hu : ∀ᶠ x in 𝓝 p, w x = u x * A x)
    (hflat : ∀ᶠ x in 𝓝 p, v x - u x = w x ^ (m+2) * e x) :
    ∃ r : E → ℂ, AnalyticAt ℂ r p ∧ r p = (m:ℂ)⁻¹ * e p * divided m (A p) (A p) ∧
      ∀ᶠ x in 𝓝 p, w x ≠ 0 → q m (v x) - q m (u x) = w x * r x := by
  obtain ⟨B,hb,hbp,hv⟩ := second_ratio m hw h0 ha he hu hflat
  refine ⟨fun x => (m : ℂ)⁻¹ * e x * divided m (A x) (B x),
    (analyticAt_const.mul he).mul (analytic_divided m ha hb), by simp only [hbp],?_⟩
  filter_upwards [hu,hv,hflat] with x hux hvx hfx
  exact fun h => q_difference m h hux hvx hfx

/-- Equation (4.6) as an equality of germs off the divisor, with an analytic
remainder across it. Qj and Qk stand for principal part plus constant.
Each positive-order tail Rj or Rk is multiplied by its own coordinate. -/
theorem glue_analytic (m : ℕ) (t : ℂ) {wk L Rj Rk Qj Qk : E → ℂ}
    (hw : AnalyticAt ℂ w p) (h0 : w p = 0)
    (ha : AnalyticAt ℂ A p) (he : AnalyticAt ℂ e p)
    (hu : ∀ᶠ x in 𝓝 p, w x = u x * A x)
    (hflat : ∀ᶠ x in 𝓝 p, t * v x - u x = w x ^ (m+2) * e x)
    (hl : AnalyticAt ℂ L p) (hn : L p ≠ 0)
    (hwk : ∀ᶠ x in 𝓝 p, wk x = w x * L x)
    (hrj : AnalyticAt ℂ Rj p) (hrk : AnalyticAt ℂ Rk p)
    (hj : ∀ᶠ x in 𝓝 p, w x ≠ 0 → q m (u x) = Qj x + w x * Rj x)
    (hk : ∀ᶠ x in 𝓝 p, wk x ≠ 0 → q m (v x) = Qk x + wk x * Rk x) :
    ∃ r : E → ℂ, AnalyticAt ℂ r p ∧
      ∀ᶠ x in 𝓝 p, w x ≠ 0 → t⁻¹ ^ m * Qk x - Qj x = w x * r x := by
  obtain ⟨r,hr,_,hg⟩ :=
    q_holomorphic_difference (v := fun x => t * v x) m hw h0 ha he hu hflat
  refine ⟨fun x => r x + Rj x - t⁻¹ ^ m * (L x * Rk x),
    (hr.add hrj).sub (analyticAt_const.mul (hl.mul hrk)),?_⟩
  filter_upwards [hg,hwk,hj,hk,hl.continuousAt.eventually_ne hn] with x eg ew ej ek en
  intro hx
  have hxk : wk x ≠ 0 := by rw [ew]; exact mul_ne_zero hx en
  have eq := eg hx
  rw [q_mul,ej hx,ek hxk,ew] at eq
  linear_combination eq

/-- If the principal parts plus constants glue modulo w, the difference
of the principal parts has an analytic extension with the prescribed
constant term. In particular t⁻ᵐ c_k - c_j equals minus its restriction. -/
theorem cech_constant (m : ℕ) (t : ℂ) {Pj Pk cj ck : E → ℂ}
    (hw : AnalyticAt ℂ w p) (h0 : w p = 0)
    (hj : AnalyticAt ℂ cj p) (hk : AnalyticAt ℂ ck p)
    (hg : ∃ r : E → ℂ, AnalyticAt ℂ r p ∧ ∀ᶠ x in 𝓝 p, w x ≠ 0 →
      t⁻¹ ^ m * (Pk x + ck x) - (Pj x + cj x) = w x * r x) :
    ∃ g : E → ℂ, AnalyticAt ℂ g p ∧ g p = cj p - t⁻¹ ^ m * ck p ∧
      ∀ᶠ x in 𝓝 p, w x ≠ 0 → t⁻¹ ^ m * Pk x - Pj x = g x := by
  obtain ⟨r,hr,he⟩ := hg
  refine ⟨fun x => cj x - t⁻¹ ^ m * ck x + w x * r x,
    (hj.sub (analyticAt_const.mul hk)).add (hw.mul hr),by simp [h0],?_⟩
  filter_upwards [he] with x hx
  intro h
  linear_combination hx h

end Analytic
end
end KT3.Gluing

#print axioms KT3.Gluing.reciprocal_difference
#print axioms KT3.Gluing.q_difference
#print axioms KT3.Gluing.inverse_pow_isBigO
#print axioms KT3.Gluing.isBigO_of_ratio
#print axioms KT3.Gluing.q_isBigO
#print axioms KT3.Gluing.glue_isBigO
#print axioms KT3.Gluing.second_ratio
#print axioms KT3.Gluing.q_holomorphic_difference
#print axioms KT3.Gluing.glue_analytic
#print axioms KT3.Gluing.cech_constant