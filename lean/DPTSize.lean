import DPTChainStep
import DPTAccDelta

/-! # §2.1. Differences of Hilbert functions of homogeneous subquotients -/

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


theorem chain_delta (h : IdealOn S J) (hm : 0 < m) (a : Chain S m d J)
    (hd : ∀ᶠ k in atTop, delta m d (qdim S J) k = 0)
    (he : IdealOn S E) (hj : J ≤ E) :
    ∀ᶠ k in atTop, delta m d (qdim S E) k = 0 := by
  induction d generalizing J E with
  | zero =>
    filter_upwards [hd] with k hk
    have e := (qdim_le he hj k).trans (show qdim S J k ≤ 0 from le_of_eq hk)
    exact le_antisymm e (Int.natCast_nonneg _)
  | succ d ih =>
    have ac := chain_acc h hm a hd
    obtain ⟨p,hp,hr,ha⟩ := a
    apply acc_delta h he hj hp ac
    exact fun _ hf hle => ih (h.cut hp) ha (pass_delta h hp hr hd) hf hle

def size (S : Series X) (J E : Levels X) (k : ℕ) : ℤ := qdim S J k - qdim S E k

theorem size_delta (h : IdealOn S J) (hm : 0 < m) (a : Chain S m d J)
    (hd : ∀ᶠ k in atTop, delta m d (qdim S J) k = 0)
    (he : IdealOn S E) (hj : J ≤ E) :
    ∀ᶠ k in atTop, delta m d (size S J E) k = 0 := by
  filter_upwards [hd,chain_delta h hm a hd he hj] with k hk hl
  unfold size
  rw [dsub,hk,hl,sub_self]

/-- Cutting a subspace may lose more than just multiples of the
equation. Thus its image is bounded above by the first difference. -/
theorem size_bound (h : IdealOn S J) (he : IdealOn S E)
    (hp : p ∈ S.R m) (hr : Regular S J m p) (k : ℕ) :
    size S (cut S J m p) (cut S E m p) (k+m) ≤ size S J E (k+m) - size S J E k := by
  have ht := qdim_le (he.colon hp) (le_colon he hp) k
  have e := qdim_step he hp k
  unfold size
  rw [qdim_cut h hp hr]
  omega

theorem size_le_cut (hj : J ≤ E) : cut S J m p ≤ cut S E m p :=
  fun k => sup_le_sup_right (hj k) _

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.chain_delta
#print axioms KT3.CI.DP.Hilbert.Third.size_delta
#print axioms KT3.CI.DP.Hilbert.Third.size_bound
