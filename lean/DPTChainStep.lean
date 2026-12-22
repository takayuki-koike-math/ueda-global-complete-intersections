import DPTQdim
import DPTDeltaOps
import DPTACC

/-! # §2.1. Finite differences after adjoining a regular section -/

open Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000

namespace KT3.CI.DP.Hilbert.Third
noncomputable section

variable {X : Type}

variable {S : Series X} {J E : Levels X} {m d k : ℕ} {p u : X → ℂ}


theorem next_delta (h : IdealOn S J) (hp : p ∈ S.R m) (hr : Regular S J m p)
    (d : ℕ) (k : ℕ) :
    delta m d (qdim S (cut S J m p)) (k+m) = delta m (d+1) (qdim S J) k := by
  rw [← dshift,funext (qdim_cut h hp hr),delta_commute,delta]

theorem pass_delta {c : ℤ} (h : IdealOn S J) (hp : p ∈ S.R m)
    (hr : Regular S J m p) (hd : ∀ᶠ k in atTop, delta m (d+1) (qdim S J) k = c) :
    ∀ᶠ k in atTop, delta m d (qdim S (cut S J m p)) k = c := by
  apply dunshift m
  filter_upwards [hd] with k hk
  exact (next_delta h hp hr d k).trans hk

theorem next_vanish {c : ℤ} (hd : ∀ᶠ k in atTop, delta m d (qdim S J) k = c) :
    ∀ᶠ k in atTop, delta m (d+1) (qdim S J) k = 0 := by
  obtain ⟨i,hi⟩ := eventually_atTop.mp hd
  filter_upwards [eventually_ge_atTop i] with k hk
  rw [delta,hi k hk,hi (k+m) (by omega),sub_self]

/-- At the bottom of the auxiliary flag the quotient is supported in
finitely many degrees. Ascending chains then stabilize at every stage. -/
theorem chain_acc (h : IdealOn S J) (hm : 0 < m) (a : Chain S m d J)
    (hd : ∀ᶠ k in atTop, delta m d (qdim S J) k = 0) : ACC S J := by
  induction d generalizing J with
  | zero =>
    apply acc_end h
    filter_upwards [hd] with k hk
    exact Int.ofNat_inj.mp hk
  | succ d ih =>
    obtain ⟨p,hp,hr,ha⟩ := a
    exact acc_up h hm hp (ih (h.cut hp) ha (pass_delta h hp hr hd))

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.next_delta
#print axioms KT3.CI.DP.Hilbert.Third.pass_delta
#print axioms KT3.CI.DP.Hilbert.Third.chain_acc
