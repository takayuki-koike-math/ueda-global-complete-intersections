import DPTDelta

/-! # §2.1. Shifts and subtraction of Hilbert functions -/

open Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000

namespace KT3.CI.DP.Hilbert.Third
noncomputable section


theorem dshift (m n d : ℕ) (f : ℕ → ℤ) (k : ℕ) :
    delta m d (fun t => f (t+n)) k = delta m d f (k+n) := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => rw [delta,ih,ih,delta,Nat.add_right_comm k m n]

theorem dsub (m d : ℕ) (f g : ℕ → ℤ) (k : ℕ) :
    delta m d (fun t => f t - g t) k = delta m d f k - delta m d g k := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => rw [delta,ih,ih,delta,delta]; abel

theorem dunshift {P : ℕ → Prop} (n : ℕ) (h : ∀ᶠ k in atTop, P (k+n)) :
    ∀ᶠ k in atTop, P k := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (a+n)] with k hk
  simpa only [Nat.sub_add_cancel (show n ≤ k by omega)] using ha (k-n) (by omega)

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.dshift
#print axioms KT3.CI.DP.Hilbert.Third.dsub
#print axioms KT3.CI.DP.Hilbert.Third.dunshift
