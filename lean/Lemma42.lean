import LaurentInverse
import AnalyticTail
import Convergence

/-!
# Lemma 4.2, as an identity of analytic germs

The finite inverses and their order of agreement come from Lemma 2.4.
The radius of each germ may depend on m. All negative power identities
are restricted to the complement of the divisor. A remainder is exhibited
as w times an analytic germ.
-/
namespace KT3.Laurent
open Filter KT3.Gluing
open scoped Topology
noncomputable section

theorem jet_eval (A : PowerSeries ℂ) (m : ℕ) (w : ℂ) :
    (∑ i ∈ Finset.range (m+1), jetCoeff A m i * w⁻¹ ^ (m-i)) =
    principalValue A m w + constantTerm A m := by
  rw [Finset.sum_range_succ]
  have hp : (∑ i ∈ Finset.range m, jetCoeff A m i * w⁻¹ ^ (m-i)) =
      principalValue A m w := by
    unfold principalValue
    refine Finset.sum_bij' (fun i _ => m-i) (fun l _ => m-l) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range, Finset.mem_Icc] at *
      omega
    · intro i hi
      simp only [Finset.mem_range, Finset.mem_Icc] at *
      omega
    · intro i hi
      simp only [Finset.mem_range] at hi
      omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      omega
    · intro i hi
      rw [jetCoeff, ite_eq_left (Finset.mem_range.mp hi)]
  rw [hp]
  simp [jetCoeff]

/-- The stage k−1 inverse. f x i represents F_{i+1} at the base of x. -/
structure FiniteInverse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : E) (k : ℕ) (f : E → ℕ → ℂ) (w u : E → ℂ) : Prop where
  coeff : ∀ i ∈ Finset.Ico 1 k, AnalyticAt ℂ (fun x => f x i) p
  regular : AnalyticAt ℂ u p
  zero : u p = 0
  equation : ∀ᶠ x in 𝓝 p, w x = u x * (1 + ∑ i ∈ Finset.Ico 1 k, f x i * u x ^ i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {p : E} {f g : E → ℕ → ℂ} {u v w wk L e : E → ℂ} {m k : ℕ}

theorem FiniteInverse.expand (h : FiniteInverse p k f w u) (hm : 0 < m) :
    ∃ r : E → ℂ, AnalyticAt ℂ r p ∧ ∀ᶠ x in 𝓝 p, w x ≠ 0 →
      q m (u x) = principalValue (previous (f x) k) m (w x) +
        constantTerm (previous (f x) k) m + w x * r x := by
  let b := fun x i => jetCoeff (previous (f x) k) m i
  have hb : ∀ i ≤ m, AnalyticAt ℂ (fun x => b x i) p := by
    intro i _
    by_cases hi : i < m
    · simp only [b, jetCoeff, ite_eq_left hi]
      exact analytic_principalCoeff h.coeff m (m-i)
    · simp only [b, jetCoeff, ite_eq_right hi]
      exact analytic_constantTerm h.coeff m
  obtain ⟨r,hr,he⟩ := previous_tail m k h.coeff h.regular h.zero h.equation hb
    (Eventually.of_forall fun x => cleared (previous_zero (f x) k) hm)
  refine ⟨r,hr,?_⟩
  filter_upwards [he] with x hx
  intro hne
  rw [← jet_eval]
  exact hx hne

/-- Equations (4.4) and (4.5) before adding F_{m+1}. -/
theorem before_correction (hm : 0 < m) (h : FiniteInverse p m f w u) :
    ∃ r : E → ℂ, AnalyticAt ℂ r p ∧ ∀ᶠ x in 𝓝 p, w x ≠ 0 →
      q m (u x) = principalValue (previous (f x) m) m (w x) +
        known (previous (f x) m) m + w x * r x := by
  obtain ⟨r,hr,he⟩ := h.expand hm
  refine ⟨r,hr,?_⟩
  filter_upwards [he] with x hx
  rw [(step (f x) hm).2.1] at hx
  exact hx

def corrected (f : ℕ → ℂ) (m : ℕ) (w : ℂ) : ℂ :=
  principalValue (previous f m) m w + (f m + known (previous f m) m)

theorem after_correction (hm : 0 < m) (h : FiniteInverse p (m+1) f w u) :
    ∃ r : E → ℂ, AnalyticAt ℂ r p ∧ ∀ᶠ x in 𝓝 p, w x ≠ 0 →
      q m (u x) = corrected (f x) m (w x) + w x * r x := by
  obtain ⟨r,hr,he⟩ := h.expand hm
  refine ⟨r,hr,?_⟩
  filter_upwards [he] with x hx
  intro hne
  have hp : principalValue (previous (f x) (m+1)) m (w x) =
      principalValue (previous (f x) m) m (w x) := by
    apply Finset.sum_congr rfl
    intro l hl
    rw [(step (f x) hm).1 l (Finset.mem_Icc.mp hl).1]
  rw [hx hne, hp, (step (f x) hm).2.2, corrected]

/-- Equation (4.6) on an overlap with w_k = w_j L. -/
theorem overlap (hm : 0 < m) (t : ℂ)
    (hj : FiniteInverse p (m+1) f w u) (hk : FiniteInverse p (m+1) g wk v)
    (hw : AnalyticAt ℂ w p) (he : AnalyticAt ℂ e p)
    (hflat : ∀ᶠ x in 𝓝 p, t * v x - u x = w x ^ (m+2) * e x)
    (hl : AnalyticAt ℂ L p) (hn : L p ≠ 0)
    (hwk : ∀ᶠ x in 𝓝 p, wk x = w x * L x) :
    ∃ r : E → ℂ, AnalyticAt ℂ r p ∧ ∀ᶠ x in 𝓝 p, w x ≠ 0 →
      t⁻¹ ^ m * corrected (g x) m (wk x) - corrected (f x) m (w x) = w x * r x := by
  obtain ⟨rj,hrj,ej⟩ := after_correction hm hj
  obtain ⟨rk,hrk,ek⟩ := after_correction hm hk
  have h0 : w p = 0 := by rw [hj.equation.self_of_nhds,hj.zero,zero_mul]
  have ha := (analytic_changePoly hj.coeff).eval hj.regular
  simp only [changePoly_eval] at ha
  exact glue_analytic m t hw h0 ha he hj.equation hflat hl hn hwk hrj hrk ej ek

end
end KT3.Laurent

#print axioms KT3.Laurent.jet_eval
#print axioms KT3.Laurent.FiniteInverse.expand
#print axioms KT3.Laurent.before_correction
#print axioms KT3.Laurent.after_correction
#print axioms KT3.Laurent.overlap
