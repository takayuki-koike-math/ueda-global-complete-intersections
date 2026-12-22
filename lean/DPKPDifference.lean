import DPHilbertPolynomial

/-! # §2.1. The Euler difference from consecutive high powers -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical Topology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge

/-- Unit backward differences of the Euler function, indexed by the twist. -/
def back : ℕ → (ℤ → ℂ) → ℤ → ℂ
  | 0, f, t => f t
  | n+1, f, t => back n f t - back n f (t-1)

theorem back_step (k n : ℕ) (f : ℤ → ℂ) (t : ℤ) :
    back n (fun z => f z - f (z-k)) t = back n f t - back n f (t-k) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [back,ih,ih,back,back,show t-1-(k : ℤ) = t-k-1 by ring]
    abel

/-- Subtract the cut in degree `k` at twist `t-1` from the cut in degree
`k+1` at twist `t`. Their leftmost twists agree. -/
theorem back_high {n k : ℕ} {f : ℤ → ℂ} {d : ℂ}
    (h : ∀ t, back n (fun z => f z - f (z-k)) t = k*d)
    (h' : ∀ t, back n (fun z => f z - f (z-(k+1 : ℕ))) t = ((k+1 : ℕ) : ℂ)*d)
    (t : ℤ) : back (n+1) f t = d := by
  have hk := h (t-1)
  have hl := h' t
  rw [back_step] at hk
  rw [back_step, Nat.cast_succ, Nat.cast_succ,
    show t-((k : ℤ)+1) = t-1-k by ring] at hl
  rw [back]
  linear_combination hl - hk

private theorem back_forward (n : ℕ) (f : ℤ → ℂ) (t : ℤ) :
    back n f t = (fwdDiff (1 : ℤ))^[n] f (t-n) := by
  induction n generalizing t with
  | zero => simp [back]
  | succ n ih =>
    have hf (g : ℤ → ℂ) (x : ℤ) : fwdDiff 1 g x = g (x+1) - g x := rfl
    rw [back, ih, ih, Function.iterate_succ_apply', hf, Nat.cast_succ,
      show t-((n : ℤ)+1)+1 = t-n by ring, show t-((n : ℤ)+1) = t-1-n by ring]

/-- The value at twist one has the indexing used for the anticanonical calculation. -/
theorem back_difference (T : Stage) (n : ℕ) :
    back n (fun t => (euler T.A n (t • Line.cl T.L) : ℂ)) 1 = (difference T n : ℂ) := by
  rw [back_forward, fwdDiff_iter_eq_sum_shift]
  symm
  unfold difference
  rw [← Finset.sum_range_reflect _ (n+1), Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have e : (1 : ℤ) - (n : ℤ) + j • (1 : ℤ) = 1 - ((n-j : ℕ) : ℤ) := by
    rw [nsmul_eq_mul, mul_one, Nat.cast_sub hj']
    ring
  rw [Nat.add_sub_cancel, Nat.choose_symm hj', value_at, e, zsmul_eq_mul, Int.cast_mul]

end
end KT3.CI.DP.Hilbert

#print axioms KT3.CI.DP.Hilbert.back_step
#print axioms KT3.CI.DP.Hilbert.back_high
#print axioms KT3.CI.DP.Hilbert.back_difference
