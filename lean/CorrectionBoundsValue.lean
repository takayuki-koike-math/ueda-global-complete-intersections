import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring
import ANNS.ChapterI.GermExpansion

/-! # Evaluating convergent real formal series

Power series with real coefficients are evaluated at a fixed point.
The operations below transport formal algebraic identities to numerical
ones whenever the participating series converge absolutely there. -/
set_option maxHeartbeats 430000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace KT3.RealSeries
open PowerSeries
noncomputable section

def Evaluates (P : PowerSeries ℝ) (t y : ℝ) : Prop :=
  HasSum (fun n => coeff n P * t ^ n) y ∧ Summable (fun n => ‖coeff n P * t ^ n‖)

namespace Evaluates
variable {t a b : ℝ} {P Q : PowerSeries ℝ}

theorem const (t c : ℝ) : Evaluates (C c) t c := by
  have hs : HasSum (fun n => coeff n (C c) * t ^ n) c := by
    convert (hasSum_ite_eq (0 : ℕ) c (SummationFilter.unconditional ℕ)) using 1
    funext n
    by_cases h : n = 0 <;> simp [coeff_C,h]
  exact ⟨hs,hs.summable.norm⟩

theorem variable_series (t : ℝ) : Evaluates X t t := by
  have hs : HasSum (fun n => coeff n (X : PowerSeries ℝ) * t ^ n) t := by
    convert (hasSum_ite_eq (1 : ℕ) t (SummationFilter.unconditional ℕ)) using 1
    funext n
    by_cases h : n = 1 <;> simp [coeff_X,h]
  exact ⟨hs,hs.summable.norm⟩

theorem add (hP : Evaluates P t a) (hQ : Evaluates Q t b) :
    Evaluates (P+Q) t (a+b) := by
  have hs : HasSum (fun n => coeff n (P+Q) * t ^ n) (a+b) := by
    simpa only [map_add,add_mul] using hP.1.add hQ.1
  exact ⟨hs,hs.summable.norm⟩

private theorem convolution {f g : ℕ → ℝ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun n : ℕ => ∑ ij ∈ Finset.antidiagonal n, f ij.1 * g ij.2) (a*b) := by
  have h := summable_mul_of_summable_norm hf.summable.norm hg.summable.norm
  rw [← hf.tsum_eq,← hg.tsum_eq,
    hf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.summable h]
  exact (summable_sum_mul_antidiagonal_of_summable_mul h).hasSum

private def term (P : PowerSeries ℝ) (t : ℝ) (n : ℕ) := coeff n P * t ^ n

private theorem term_mul (t : ℝ) (P Q : PowerSeries ℝ) :
    term (P*Q) t = fun n : ℕ =>
      ∑ ij ∈ Finset.antidiagonal n, term P t ij.1 * term Q t ij.2 := by
  funext n
  rw [term,coeff_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [← Finset.mem_antidiagonal.mp hij,pow_add,term,term]
  ring

theorem mul (hP : Evaluates P t a) (hQ : Evaluates Q t b) :
    Evaluates (P*Q) t (a*b) := by
  have hp : HasSum (term P t) a := hP.1
  have hq : HasSum (term Q t) b := hQ.1
  have hs : HasSum (term (P*Q) t) (a*b) := by
    rw [term_mul]
    exact convolution (f := term P t) (g := term Q t) hp hq
  exact ⟨hs,hs.summable.norm⟩

theorem quadratic {α β d : ℝ} (hP : Evaluates P t a)
    (he : P = C α * P^2 + C d * (X*P) + C β * X) :
    a = α * a^2 + d * (t*a) + β * t := by
  rw [sq] at he ⊢
  have hx := variable_series t
  have hs := (((const t α).mul (hP.mul hP)).add
    ((const t d).mul (hx.mul hP))).add ((const t β).mul hx)
  rw [← he] at hs
  exact hP.1.unique hs.1

end Evaluates
end
end KT3.RealSeries
#print axioms KT3.RealSeries.Evaluates.const
#print axioms KT3.RealSeries.Evaluates.variable_series
#print axioms KT3.RealSeries.Evaluates.add
#print axioms KT3.RealSeries.Evaluates.mul
#print axioms KT3.RealSeries.Evaluates.quadratic
