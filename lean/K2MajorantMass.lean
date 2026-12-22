import RealMajorant

/-! # Finite convolutions for the higher-codimension majorant -/
namespace KT3.CI.K2

open PowerSeries Ueda
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5400
local notation "PS" => PowerSeries ℝ

/-- Coefficient sum corresponding to the product with a variation of
the base coordinate. All contributing degrees of A are less than n. -/
def mass (A : PS) (R : ℝ) (n : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 n, coeff l A * ∑ k ∈ Finset.Icc 1 n, R ^ k * coeff (n-l) (A^k)

def chunk (A : PS) (R : ℝ) (n : ℕ) : PS :=
  A * ∑ k ∈ Finset.Icc 1 n, (C R * A)^k

theorem mass_eq {A : PS} (h0 : coeff 0 A = 0) (R : ℝ) (n : ℕ) :
    mass A R n = coeff n (chunk A R n) := by
  let H := ∑ k ∈ Finset.Icc 1 n, (C R * A)^k
  have he (l : ℕ) : coeff (n-l) H = ∑ k ∈ Finset.Icc 1 n, R^k * coeff (n-l) (A^k) := by
    simp only [H,map_sum,mul_pow,← map_pow,coeff_C_mul]
  change mass A R n = coeff n (A * H)
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun p : ℕ × ℕ => coeff p.1 A * coeff p.2 H) n]
  simp only [mass,he]
  apply Finset.sum_subset
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  intro i hi hni
  simp only [Finset.mem_range,Finset.mem_Icc] at hi hni
  rw [show i = 0 by omega,h0,zero_mul]

private theorem step (X : PS) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 (n+1), X^k) = X^(n+1) + ∑ k ∈ Finset.Icc 1 n, X^k := by
  have e : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext i
    simp only [Finset.mem_insert,Finset.mem_Icc]
    omega
  rw [e,Finset.sum_insert (by simp)]

private theorem geometric (X : PS) (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 (n+1), X^k) = X * (1 + ∑ k ∈ Finset.Icc 1 n, X^k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [step X (n+1),ih]
    rw [← ih,step X n,pow_succ X (n+1)]
    have t := ih
    rw [step X n] at t
    linear_combination t

theorem chunk_step (A : PS) (K R : ℝ) (n : ℕ) :
    C K * chunk A R (n+1) =
      C (K*R) * A^2 + (C K * chunk A R n) * (C R * A) := by
  rw [chunk,geometric,chunk,map_mul]
  ring

theorem chunk_bound {A : PS} {K R : ℝ} (hR : 0 ≤ R) (ha : CoeffNonnegative A)
    (h : CoeffLE (C (K*R+R) * A^2) A) (n : ℕ) :
    CoeffLE (C K * chunk A R n) A := by
  induction n with
  | zero =>
    intro m
    simpa [chunk] using ha m
  | succ n ih =>
    intro m
    rw [chunk_step,map_add]
    have hle := coeffLE_mul_right ih (coeffNonnegative_C_mul hR ha) m
    refine (add_le_add le_rfl hle).trans ?_
    rw [← map_add,show C (K*R) * A^2 + A * (C R * A) = C (K*R+R) * A^2 by rw [map_add]; ring]
    exact h m

end
end KT3.CI.K2
#print axioms KT3.CI.K2.mass_eq
#print axioms KT3.CI.K2.chunk_step
#print axioms KT3.CI.K2.chunk_bound
