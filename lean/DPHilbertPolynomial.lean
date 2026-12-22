import DPHilbertDifference
import Mathlib.Algebra.Group.ForwardDiff

/-! # §2.1. The leading Hilbert coefficient and the dimension of the complete system -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open Tangent AnalyticGeometry KodairaEmbedding

variable {T : Stage} {n : ℕ}

theorem value_at (T : Stage) (n j : ℕ) :
    value T n j = euler T.A n ((1-(j : ℤ)) • Line.cl T.L) := by
  cases j with
  | zero => rw [value,Nat.cast_zero,sub_zero,one_smul]
  | succ j =>
    rw [value, Nat.cast_succ, show 1-((j : ℤ)+1) = -(j : ℤ) by ring,
      neg_smul,natCast_zsmul]

theorem difference_of_polynomial (P : Polynomial ℂ) (hn : P.natDegree = n)
    (hP : ∀ t : ℤ, P.eval (t : ℂ) = (euler T.A n (t • Line.cl T.L) : ℂ)) :
    (difference T n : ℂ) = P.leadingCoeff * n.factorial := by
  have h := congrFun P.fwdDiff_iter_degree_eq_factorial (1-(n : ℂ))
  rw [hn,fwdDiff_iter_eq_sum_shift] at h
  refine Eq.trans ?_ h
  unfold difference
  rw [← Finset.sum_range_reflect _ (n+1), Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have e : (1 : ℂ) - (n : ℂ) + j • (1 : ℂ) = ((1-((n-j : ℕ) : ℤ) : ℤ) : ℂ) := by
    rw [nsmul_eq_mul, mul_one,Int.cast_sub,Int.cast_one,Int.cast_natCast,Nat.cast_sub hj']
    ring
  rw [Nat.add_sub_cancel,Nat.choose_symm hj',value_at,e,hP,zsmul_eq_mul,Int.cast_mul]

variable [T2Space T.X] [CompactSpace T.X]

/-- The external Hilbert-polynomial input is separated from the del Pezzo
calculation. Only the degree and leading coefficient are needed. -/
def PolynomialComparison (b : T.A.Pure n) : Prop :=
  ∃ P : Polynomial ℂ, P.natDegree = n ∧
    (∀ t : ℤ, P.eval (t : ℂ) = (euler T.A n (t • Line.cl T.L) : ℂ)) ∧
    P.leadingCoeff * n.factorial = Degree.top (S:=T) b

theorem PolynomialComparison.difference_eq_top {b : T.A.Pure n}
    (hP : PolynomialComparison (T:=T) b) :
    (difference T n : ℂ) = Degree.top (S:=T) b := by
  obtain ⟨P,hn,h,e⟩ := hP
  exact (difference_of_polynomial P hn h).trans e

variable [ConnectedSpace T.X] [SecondCountableTopology T.X] {r : ℕ}
    (b : T.A.Pure (r+2)) {m : ℕ} (hm : 0 < m) (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (canonical b) = (r+1) • Line.cl T.L)
    (hd : Degree.top (S:=T) b = 1) (hP : PolynomialComparison (T:=T) b)

include hm hp he hd hP in
theorem dimension : Module.finrank ℂ (Global T.L) = r+2 :=
  sections_of_top_difference b hm hp he hP.difference_eq_top hd

end
end KT3.CI.DP.Hilbert

#print axioms KT3.CI.DP.Hilbert.value_at
#print axioms KT3.CI.DP.Hilbert.difference_of_polynomial
#print axioms KT3.CI.DP.Hilbert.PolynomialComparison.difference_eq_top
#print axioms KT3.CI.DP.Hilbert.dimension
