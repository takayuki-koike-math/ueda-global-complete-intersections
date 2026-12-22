import DPTACC
import DPTQdim
import DPTDeltaOps

/-! # §2.2. Differences of quotient dimensions along an ascending chain -/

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

variable {S : Series X} {J E : Levels X} {m d : ℕ} {p : X → ℂ}

/-- The order-`d` differences agree after a shift at each step of the
chain. Once the ideals stabilize, these differences are invariant under
the shift. This invariance descends to the first ideal. -/
theorem acc_delta (_h : IdealOn S J) (he : IdealOn S E) (hj : J ≤ E)
    (hp : p ∈ S.R m) (a : ACC S J)
    (H : ∀ F, IdealOn S F → cut S J m p ≤ F →
      ∀ᶠ k in atTop, delta m d (qdim S F) k = 0) :
    ∀ᶠ k in atTop, delta m (d+1) (qdim S E) k = 0 := by
  let f := fun i : ℕ => (fun G => colon S G m p)^[i] E
  have step (i : ℕ) : f (i+1) = colon S (f i) m p := Function.iterate_succ_apply' _ _ _
  have hi (i : ℕ) : IdealOn S (f i) := by
    induction i with
    | zero => exact he
    | succ i ih => rw [step]; exact ih.colon hp
  have hf : Monotone f := by
    apply monotone_nat_of_le_succ
    intro i
    rw [step]
    exact le_colon (hi i) hp
  have hJ (i : ℕ) : J ≤ f i := hj.trans (hf (Nat.zero_le i))
  let D := fun i => delta m d (qdim S (f i))
  have adj (i : ℕ) : ∀ᶠ k in atTop, D i (k+m) = D (i+1) k := by
    let G := cut S (f i) m p
    have hG : cut S J m p ≤ G := fun k => sup_le_sup (hJ i k) le_rfl
    have eq : (fun k => qdim S G (k+m)) =
        fun k => qdim S (f i) (k+m) - qdim S (f (i+1)) k := by
      funext k
      rw [step,qdim_step (hi i) hp,add_sub_cancel_right]
    obtain ⟨N,hN⟩ := eventually_atTop.mp (H G ((hi i).cut hp) hG)
    filter_upwards [eventually_ge_atTop N] with k hk
    have hz := hN (k+m) (by omega)
    rw [← dshift m m d,eq,dsub,dshift] at hz
    exact sub_eq_zero.mp hz
  have descend (i : ℕ) (h : ∀ᶠ k in atTop, D i (k+m) = D i k) :
      ∀ᶠ k in atTop, D 0 (k+m) = D 0 k := by
    induction i with
    | zero => exact h
    | succ i ih =>
      apply ih
      apply dunshift m
      obtain ⟨N,hN⟩ := eventually_atTop.mp (adj i)
      filter_upwards [eventually_ge_atTop N,h] with k hk heq
      rw [hN (k+m) (by omega),hN k hk,heq]
  obtain ⟨l,hl⟩ := a f hf hi hJ
  have eq : D (l+1) = D l := congrArg (fun G => delta m d (qdim S G)) (hl _ (Nat.le_succ _))
  have hs := adj l
  rw [eq] at hs
  filter_upwards [descend l hs] with k hk
  rw [delta]
  exact sub_eq_zero.mpr hk

end
end KT3.CI.DP.Hilbert.Third

#print axioms KT3.CI.DP.Hilbert.Third.acc_delta
