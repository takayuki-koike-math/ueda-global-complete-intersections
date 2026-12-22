import K2MajorantMass

/-! # A convergent real majorant for the torsion case

Normalize the quadratic majorant by its linear term. A quadratic bound
then dominates each finite geometric sum needed for mixed overlaps.
The exponential bound uses the SiegelMajorant coefficient theorem. -/
namespace KT3.CI.K2

open PowerSeries Ueda
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5400
local notation "PS" => PowerSeries ℝ

def scaled (L : ℝ) : PS := C L⁻¹ * mk (Majorant.coeff L 1)

theorem scaled_nonnegative {L : ℝ} (hL : 0 < L) : CoeffNonnegative (scaled L) := by
  intro n
  rw [scaled,coeff_C_mul,coeff_mk]
  exact mul_nonneg (inv_nonneg.mpr hL.le) (Majorant.coeff_nonneg hL one_pos n)

theorem scaled_square {L : ℝ} (hL : 0 < L) :
    CoeffLE (C L * scaled L ^ 2) (scaled L) := by
  let B : PS := mk (Majorant.coeff L 1)
  have hb : CoeffNonnegative B := by
    intro i
    rw [show B = mk (Majorant.coeff L 1) from rfl,coeff_mk]
    exact Majorant.coeff_nonneg hL one_pos i
  have e : B = C 2 * B ^ 2 + C 1 * (X * B) + C L * X :=
    Majorant.formal_equation L 1
  have he : C L * (C L⁻¹ * B)^2 = C L⁻¹ * B^2 := by
    rw [mul_pow,← mul_assoc,← map_pow,← map_mul,show L * (L⁻¹)^2 = L⁻¹ by field_simp]
  intro n
  change coeff n (C L * (C L⁻¹ * B)^2) ≤ coeff n (C L⁻¹ * B)
  rw [he,coeff_C_mul,coeff_C_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hL.le)
  have hh := congrArg (coeff n) e
  rw [map_add,map_add,coeff_C_mul,coeff_C_mul,coeff_C_mul] at hh
  have h₁ := coeffNonnegative_pow hb 2 n
  have h₂ := coeffNonnegative_mul coeffNonnegative_X hb n
  have h₃ := mul_nonneg hL.le (coeffNonnegative_X n)
  linarith only [hh,h₁,h₂,h₃]

theorem scaled_growth {L : ℝ} (hL : 0 < L) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ d : ℕ, coeff (d+2) (scaled L) ≤ D ^ (d+1) := by
  obtain ⟨B,T,hB,hT,h⟩ := Majorant.coeff_exp_bound hL one_pos
  let H := L⁻¹ * B * T
  have hH : 0 < H := by unfold H; positivity
  have h1 : 1 ≤ max 1 H := le_max_left _ _
  refine ⟨max 1 H * max 1 T,one_le_mul_of_one_le_of_one_le h1 (le_max_left _ _),?_⟩
  intro d
  have hl : H ≤ max 1 H ^ (d+1) := by
    rw [pow_succ]
    exact (le_max_right 1 H).trans (le_mul_of_one_le_left (zero_le_one.trans h1) (one_le_pow₀ h1))
  rw [scaled,coeff_C_mul,coeff_mk,mul_pow]
  refine (mul_le_mul_of_nonneg_left (h (d+2)) (inv_nonneg.mpr hL.le)).trans ?_
  rw [pow_succ T (d+1),mul_comm (T^(d+1)),← mul_assoc,← mul_assoc]
  exact mul_le_mul hl (pow_le_pow_left₀ hT.le (le_max_right _ _) _)
    (pow_nonneg hT.le _) (hH.le.trans hl)

theorem majorant {K R : ℝ} (hK : 0 < K) (hR : 0 < R) :
    ∃ (A : PS) (D : ℝ), 1 ≤ D ∧ coeff 0 A = 0 ∧ 1 ≤ coeff 1 A ∧
      (∀ n, 0 ≤ coeff n A) ∧ (∀ n, 2 ≤ n → K * mass A R n ≤ coeff n A) ∧
      ∀ d, coeff (d+2) A ≤ D^(d+1) := by
  let L := K*R+R
  have hL : 0 < L := by unfold L; positivity
  have h0 : coeff 0 (scaled L) = 0 := by simp [scaled]
  have h1 : coeff 1 (scaled L) = 1 := by simp [scaled,hL.ne']
  obtain ⟨D,hD,hd⟩ := scaled_growth hL
  refine ⟨scaled L,D,hD,h0,h1.ge,scaled_nonnegative hL,?_,hd⟩
  intro n _
  rw [mass_eq h0,← coeff_C_mul]
  exact chunk_bound hR.le (scaled_nonnegative hL) (scaled_square hL) n n

end
end KT3.CI.K2
#print axioms KT3.CI.K2.scaled_nonnegative
#print axioms KT3.CI.K2.scaled_square
#print axioms KT3.CI.K2.scaled_growth
#print axioms KT3.CI.K2.majorant
