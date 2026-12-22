import Mathlib.Order.Filter.AtTopBot.Basic

/-! # §2.1. Growth of the dimensions in the third multiplication step -/

namespace KT3.CI.DP.Hilbert
open Filter

/-- Convexity propagates a lower bound on the gain along a progression. -/
private theorem gain_lower {K : ℕ → ℕ} {m k d : ℕ}
    (hc : ∀ j, K (j+m) + K (j+m) ≤ K j + K (j+m+m))
    (h : K k + d ≤ K (k+m)) (t : ℕ) :
    K k + t*d ≤ K (k+t*m) := by
  have step (i : ℕ) : K (k+i*m) + d ≤ K (k+i*m+m) := by
    induction i with
    | zero => simpa using h
    | succ i ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      have := hc (k+i*m)
      omega
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc k]
    have := step t
    omega

private theorem gain_upper {K : ℕ → ℕ} {m d : ℕ}
    (h : ∀ j, K (j+m) ≤ K j + d) (k t : ℕ) :
    K (k+t*m) ≤ K k + t*d := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc k]
    have := h (k+t*m)
    omega

/-- The linear bound rules out a gain exceeding the size of the shift. -/
private theorem gain_bound {K : ℕ → ℕ} {m C : ℕ} (h : ∀ k, K k ≤ k+C)
    (hc : ∀ j, K (j+m) + K (j+m) ≤ K j + K (j+m+m))
    (k : ℕ) : K (k+m) ≤ K k + m := by
  by_contra hn
  have hl := gain_lower (k := k) (d := m+1) hc (by omega) (k+C+1)
  have hu := h (k+(k+C+1)*m)
  rw [Nat.mul_succ] at hl
  omega

private theorem peak_gain {K : ℕ → ℕ} {m : ℕ} (h : ∀ k, K k ≤ K (k+m))
    (B : ℕ) (hu : ∀ k, K (k+m) ≤ K k + B) :
    ∃ d ≤ B, (∀ k, K (k+m) ≤ K k + d) ∧ ∃ j, K j + d ≤ K (j+m) := by
  induction B with
  | zero => exact ⟨0,le_rfl,hu,0,h 0⟩
  | succ B ih =>
    by_cases he : ∃ j, K j + (B+1) ≤ K (j+m)
    · exact ⟨B+1,le_rfl,hu,he⟩
    obtain ⟨d,hd,h₁,h₂⟩ := ih (fun k => by
      have := not_exists.mp he k
      omega)
    exact ⟨d,Nat.le_succ_of_le hd,h₁,h₂⟩

/-- Compare maximal gains for consecutive shifts over the common
length `m*(m+1)`. The maximal gain for `m` is either zero or `m`,
so either the dimensions or their deficits are uniformly bounded. -/
theorem growth_dichotomy (K : ℕ → ℕ) (C : ℕ) (h : ∀ k, K k ≤ k + C)
    (hstep : ∀ᶠ m in Filter.atTop, ∀ k, K k ≤ K (k+m) ∧
      K (k+m)+K (k+m) ≤ K k + K (k+m+m)) :
    (∃ B : ℕ, ∀ k, K k ≤ B) ∨ (∃ B : ℕ, ∀ k, k ≤ K k + B) := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp hstep
  let m := a+1
  have hm : a ≤ m := Nat.le_succ _
  have hp : 0 < m := Nat.succ_pos _
  have h₁ := ha m hm
  have h₂ := ha (m+1) (Nat.le_succ_of_le hm)
  have c₁ := fun k => (h₁ k).2
  have c₂ := fun k => (h₂ k).2
  obtain ⟨d,hd,ud,i,li⟩ := peak_gain (fun k => (h₁ k).1) m (gain_bound h c₁)
  obtain ⟨e,_,ue,j,lj⟩ := peak_gain (fun k => (h₂ k).1) (m+1) (gain_bound h c₂)
  have eq : (m+1)*d = m*e := by
    have h₃ := gain_lower c₁ li (m+1)
    have h₄ := gain_upper ue i m
    have h₅ := gain_lower c₂ lj m
    have h₆ := gain_upper ud j (m+1)
    rw [Nat.mul_comm (m+1) m] at h₃ h₆
    omega
  have hlarge (k : ℕ) : k + m ≤ (k+1)*m := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right k hp) _
  by_cases hz : d = 0
  · left
    refine ⟨K 0,fun k => ?_⟩
    have hlu := hlarge k
    have hu := gain_upper ud 0 (k+1)
    rw [hz,Nat.mul_zero,Nat.add_zero,Nat.zero_add] at hu
    have hl := (ha ((k+1)*m-k) (by omega) k).1
    rw [Nat.add_sub_of_le (by omega : k ≤ (k+1)*m)] at hl
    exact hl.trans hu
  have hd' : d = m := by
    rw [Nat.succ_mul] at eq
    have he : d+1 ≤ e := by
      by_contra hn
      have := Nat.mul_le_mul_left m (show e ≤ d by omega)
      omega
    have e' := Nat.mul_le_mul_left m he
    rw [Nat.mul_succ] at e'
    omega
  right
  refine ⟨i,fun k => ?_⟩
  have hl := gain_lower c₁ li (k+1)
  rw [hd'] at hl
  have hlu := hlarge k
  have hu := gain_bound h (fun t => (ha (i+(k+1)*m-k) (by omega) t).2) k
  rw [Nat.add_sub_of_le (by omega : k ≤ i+(k+1)*m)] at hu
  omega

end KT3.CI.DP.Hilbert

#print axioms KT3.CI.DP.Hilbert.growth_dichotomy
