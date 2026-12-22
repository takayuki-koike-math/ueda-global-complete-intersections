import DPKPDifference

/-! # §2.2. Positivity of the difference from high-degree cuts -/

namespace KT3.CI.DP.Hilbert

/-- Subtract consecutive high-degree shifts to recover the integral unit
difference. Summing it along a high-degree shift gives its positivity. -/
theorem positive_difference {n : ℕ} {f : ℤ → ℂ}
    (h : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ d : ℤ, 0 < d ∧
      ∀ t, back n (fun z => f z - f (z-k)) t = (d : ℂ)) :
    ∃ d : ℤ, 0 < d ∧ ∀ t, back (n+1) f t = (d : ℂ) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨a,ha,ha'⟩ := hk k le_rfl
  obtain ⟨b,_,hb'⟩ := hk (k+1) (Nat.le_succ _)
  have hs (t : ℤ) : back (n+1) f t = ((b-a : ℤ) : ℂ) := by
    have h₁ := ha' (t-1)
    have h₂ := hb' t
    rw [back_step] at h₁
    rw [back_step,Nat.cast_succ,show t-((k : ℤ)+1) = t-1-k by ring] at h₂
    rw [back, Int.cast_sub]
    linear_combination h₂ - h₁
  refine ⟨b-a,?_,hs⟩
  have ht (j : ℕ) (t : ℤ) :
      back n f t - back n f (t-j) = (((j : ℤ) * (b-a) : ℤ) : ℂ) := by
    induction j generalizing t with
    | zero => simp
    | succ j ih =>
      have hl := hs t
      rw [back] at hl
      rw [Nat.cast_succ,show t-((j : ℤ)+1) = t-1-j by ring,add_mul,one_mul,Int.cast_add]
      linear_combination hl + ih (t-1)
  have h₀ := ha' 0
  rw [back_step,ht] at h₀
  have he : (k : ℤ) * (b-a) = a := by exact_mod_cast h₀
  exact pos_of_mul_pos_right (he.symm ▸ ha : 0 < (k : ℤ) * (b-a)) (by omega)

end KT3.CI.DP.Hilbert

#print axioms KT3.CI.DP.Hilbert.positive_difference
