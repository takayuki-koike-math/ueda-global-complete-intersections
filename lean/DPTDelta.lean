import DPTKernel

/-! # §2.2. Changing the step in the finite differences of section dimensions -/

open Filter
set_option maxHeartbeats 1600000

namespace KT3.CI.DP.Hilbert.Third

def delta (m : ℕ) : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, k => f k
  | n+1, f, k => delta m n f (k+m) - delta m n f k

theorem delta_commute (m n d : ℕ) (f : ℕ → ℤ) (k : ℕ) :
    delta m d (fun t => f (t+n) - f t) k = delta m d f (k+n) - delta m d f k := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    rw [delta,ih,ih,delta,delta,Nat.add_right_comm k m n]
    abel

private theorem unit_sum {f : ℕ → ℤ} {c : ℤ}
    (h : ∀ᶠ k in atTop, f (k+1) - f k = c) (m : ℕ) :
    ∀ᶠ k in atTop, f (k+m) - f k = m*c := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N] with k hk
  induction m with
  | zero => simp
  | succ m ih =>
    have e := hN (k+m) (by omega)
    rw [← Nat.add_assoc,Nat.cast_succ,add_mul,one_mul]
    omega

theorem step_change {f : ℕ → ℤ} {d m : ℕ} {c : ℤ}
    (h : ∀ᶠ k in atTop, delta 1 d f k = c) :
    ∀ᶠ k in atTop, delta m d f k = (m : ℤ)^d * c := by
  induction d generalizing f with
  | zero => simpa [delta] using h
  | succ d ih =>
    have h' : ∀ᶠ k in atTop, delta 1 d (fun i => f (i+1) - f i) k = c := by
      filter_upwards [h] with k hk
      rw [delta_commute]
      exact hk
    have e : ∀ᶠ k in atTop, delta m d f (k+1) - delta m d f k = (m : ℤ)^d * c := by
      filter_upwards [ih h'] with k hk
      rwa [delta_commute] at hk
    rw [pow_succ',mul_assoc]
    exact unit_sum e m

private theorem next_zero {f : ℕ → ℤ} {d m : ℕ}
    (h : ∀ᶠ k in atTop, delta m d f k = 0) :
    ∀ᶠ k in atTop, delta m (d+1) f k = 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N] with k hk
  rw [delta,hN (k+m) (by omega),hN k hk,sub_zero]

private theorem higher_zero {f : ℕ → ℤ} {d m : ℕ}
    (h : ∀ᶠ k in atTop, delta m d f k = 0) {t : ℕ} (ht : d ≤ t) :
    ∀ᶠ k in atTop, delta m t f k = 0 := by
  induction t,ht using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact next_zero ih

private theorem derive_zero {f : ℕ → ℤ} {a m : ℕ}
    (h : ∀ᶠ k in atTop, delta m a f k = 0) (n : ℕ) :
    ∀ᶠ k in atTop, delta m a (fun t => f (t+n) - f t) k = 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop N] with k hk
  rw [delta_commute,hN (k+n) (by omega),hN k hk,sub_zero]

/-- Two consecutive step sizes suffice to annihilate a higher unit difference. -/
private theorem adjacent_zero {f : ℕ → ℤ} {m a b : ℕ}
    (h : ∀ᶠ k in atTop, delta m a f k = 0)
    (h' : ∀ᶠ k in atTop, delta (m+1) b f k = 0) :
    ∀ᶠ k in atTop, delta 1 (a+b) f k = 0 := by
  induction a generalizing b f with
  | zero => exact higher_zero (m:=1) (d:=0) (f:=f) h (Nat.zero_le _)
  | succ a ih =>
    induction b generalizing f with
    | zero => exact higher_zero (m:=1) (d:=0) (f:=f) h' (Nat.zero_le _)
    | succ b jh =>
      have hl : ∀ᶠ k in atTop, delta m a (fun t => f (t+m) - f t) k = 0 := by
        filter_upwards [h] with k hk
        rw [delta_commute]
        exact hk
      have hr : ∀ᶠ k in atTop, delta (m+1) b (fun t => f (t+(m+1)) - f t) k = 0 := by
        filter_upwards [h'] with k hk
        rw [delta_commute]
        exact hk
      obtain ⟨N,hN⟩ := eventually_atTop.mp ((ih hl (derive_zero h' m)).and
          (jh (derive_zero h (m+1)) hr))
      filter_upwards [eventually_ge_atTop (N+m)] with k hk
      let l := k-m
      have hl' : k = l+m := by omega
      obtain ⟨u,v⟩ := hN l (by omega)
      rw [delta_commute,show a+(b+1)=a+1+b by omega] at u
      rw [delta_commute,← Nat.add_assoc l m 1] at v
      rw [hl',Nat.add_succ,delta]
      omega

private theorem prev_const {f : ℕ → ℤ} {d : ℕ}
    (h : ∀ᶠ k in atTop, delta 1 (d+1) f k = 0) :
    ∃ c : ℤ, ∀ᶠ k in atTop, delta 1 d f k = c := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨delta 1 d f N,?_⟩
  filter_upwards [eventually_ge_atTop N] with k hk
  induction k,hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    exact (sub_eq_zero.mp (show delta 1 d f (k+1) - delta 1 d f k = 0 from hN k hk)).trans ih

private theorem descend_zero {f : ℕ → ℤ} {m d t : ℕ} (hm : 0 < m)
    (h : ∀ᶠ k in atTop, delta m d f k = 0) (ht : d ≤ t)
    (u : ∀ᶠ k in atTop, delta 1 t f k = 0) :
    ∀ᶠ k in atTop, delta 1 d f k = 0 := by
  induction t,ht using Nat.le_induction with
  | base => exact u
  | succ t ht ih =>
    obtain ⟨c,hc⟩ := prev_const u
    obtain ⟨k,hk,hk'⟩ := ((step_change (m:=m) hc).and (higher_zero h ht)).exists
    have hzero : c = 0 := (mul_eq_zero.mp (hk.symm.trans hk')).resolve_left (by positivity)
    exact ih (hzero ▸ hc)

theorem step_one {f : ℕ → ℤ} {d : ℕ}
    (h : ∀ᶠ m in atTop, ∀ᶠ k in atTop, delta m d f k = 0) :
    ∃ c : ℤ, ∀ᶠ k in atTop, delta 1 (d-1) f k = c := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let m := N+1
  have h₁ := hN m (by omega)
  have h₂ := hN (m+1) (by omega)
  have hd := descend_zero (show 0 < m by omega) h₁ (Nat.le_add_right d d) (adjacent_zero h₁ h₂)
  cases d with
  | zero => exact ⟨0,hd⟩
  | succ d => exact prev_const hd

/-- On one residue class, a strict inequality of differences propagates
downward after shifting the starting index sufficiently far. -/
private theorem progression_contradiction {f g : ℕ → ℤ} {m d n : ℕ}
    (h : ∀ k, g (n+k*m) ≤ f (n+k*m))
    (hp : ∀ k, delta m d f (n+k*m) < delta m d g (n+k*m)) : False := by
  induction d generalizing n with
  | zero => exact (not_lt.mpr (h 0)) (hp 0)
  | succ d ih =>
    have grow (k : ℕ) : delta m d g n - delta m d f n + k ≤
        delta m d g (n+k*m) - delta m d f (n+k*m) := by
      induction k with
      | zero => simp
      | succ k hk =>
        have h' := hp k
        rw [delta,delta] at h'
        rw [Nat.succ_mul,← Nat.add_assoc]
        omega
    let b := (delta m d f n - delta m d g n).natAbs + 1
    apply ih (n:=n+b*m)
    · intro k
      rw [Nat.add_assoc,← Nat.add_mul]
      exact h _
    · intro k
      rw [Nat.add_assoc,← Nat.add_mul]
      have hb := grow (b+k)
      unfold b at hb ⊢
      omega

/-- Compare the highest potentially nonzero difference independently
on each residue class modulo the degree of the auxiliary cut. -/
theorem delta_mono {f g : ℕ → ℤ} {m d : ℕ} (hm : 0 < m)
    (h : ∀ᶠ k in atTop, g k ≤ f k)
    (hg : ∀ᶠ k in atTop, delta m (d+1) g k = 0)
    (hf : ∀ᶠ k in atTop, delta m d f k ≤ 0) :
    ∀ᶠ k in atTop, delta m d g k ≤ 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (hg.and hf))
  filter_upwards [eventually_ge_atTop N] with n hn
  by_contra! pos
  have hnk (k : ℕ) : N ≤ n+k*m :=
    hn.trans (Nat.le_add_right n k |>.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right k hm) _))
  have hc (k : ℕ) : delta m d g (n+k*m) = delta m d g n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have e := (hN _ (hnk k)).2.1
      rw [delta] at e
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact (sub_eq_zero.mp e).trans ih
  apply progression_contradiction (m:=m) (d:=d) (n:=n) (f:=f) (g:=g)
  · exact fun k => (hN _ (hnk k)).1
  · intro k
    rw [hc k]
    exact lt_of_le_of_lt (hN _ (hnk k)).2.2 pos

end KT3.CI.DP.Hilbert.Third

#print axioms KT3.CI.DP.Hilbert.Third.delta
#print axioms KT3.CI.DP.Hilbert.Third.delta_commute
#print axioms KT3.CI.DP.Hilbert.Third.step_change
#print axioms KT3.CI.DP.Hilbert.Third.step_one
#print axioms KT3.CI.DP.Hilbert.Third.delta_mono
