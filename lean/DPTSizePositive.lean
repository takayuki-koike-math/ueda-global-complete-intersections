import DPTSize

/-! # §2.1. A nonzero ideal has positive top difference -/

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


/-- A nonzero class of degree below the auxiliary degree survives
each auxiliary equation. If its submodule had nonpositive leading
difference, this would force eventual vanishing at the last stage. -/
theorem size_nonzero (h : IdealOn S J) (he : IdealOn S E) (hj : J ≤ E)
    (hm : k < m) (hu : u ∈ E k) (hn : u ∉ J k)
    (a : Chain S m (d+1) J) (hd : ∀ᶠ i in atTop, delta m (d+1) (qdim S J) i = 0)
    (hs : ∀ᶠ i in atTop, delta m d (size S J E) i ≤ 0) : False := by
  have hpos : 0 < m := by omega
  induction d generalizing J E with
  | zero =>
    obtain ⟨p,hp,hr,_⟩ := a
    obtain ⟨N,hN⟩ := eventually_atTop.mp hs
    have grow (t : ℕ) : ∃ w ∈ E (k+t*m), w ∉ J (k+t*m) := by
      induction t with
      | zero => simpa using (show ∃ w ∈ E k, w ∉ J k from ⟨u,hu,hn⟩)
      | succ t ih =>
        obtain ⟨w,hw,hw'⟩ := ih
        rw [Nat.succ_mul,← Nat.add_assoc]
        exact ⟨_,he.mul hp hw,mt (hr _ _ (he.le _ hw)) hw'⟩
    obtain ⟨w,hw,hw'⟩ := grow N
    have lt := qdim_strict he hj hw hw'
    have le : qdim S J (k+N*m) - qdim S E (k+N*m) ≤ 0 :=
      hN _ ((Nat.le_mul_of_pos_right N hpos).trans (Nat.le_add_left _ _))
    omega
  | succ d ih =>
    obtain ⟨p,hp,hr,ha⟩ := a
    have hd' := pass_delta h hp hr hd
    have hj' : cut S J m p ≤ cut S E m p := size_le_cut hj
    refine ih (h.cut hp) (he.cut hp) hj' ((le_cut _ _ _ _ _) hu)
      (by rwa [cut_lt hm]) ha hd' ?_
    let G := size S (cut S J m p) (cut S E m p)
    let F := size S J E
    have dg := size_delta (h.cut hp) hpos ha hd' (he.cut hp) hj'
    have hg : ∀ᶠ i in atTop, delta m (d+1) (fun j => G (j+m)) i = 0 := by
      obtain ⟨N,hN⟩ := eventually_atTop.mp dg
      filter_upwards [eventually_ge_atTop N] with i hi
      rw [dshift]
      exact hN _ (by omega)
    have hf : ∀ᶠ i in atTop, delta m d (fun j => F (j+m) - F j) i ≤ 0 := by
      filter_upwards [hs] with i hi
      rw [delta_commute]
      exact hi
    apply dunshift m
    filter_upwards [delta_mono hpos (Eventually.of_forall (size_bound h he hp hr)) hg hf]
      with i hi
    rw [dshift] at hi
    exact hi

theorem size_positive (h : IdealOn S J) (he : IdealOn S E) (hj : J ≤ E)
    (hu : u ∈ E k) (hn : u ∉ J k)
    (hd : ∀ᶠ i in atTop, delta 1 d (qdim S J) i = 1)
    (a : ∀ᶠ m in atTop, Chain S m (d+1) J) :
    ∃ c : ℤ, 0 < c ∧ ∀ᶠ i in atTop, delta 1 d (size S J E) i = c := by
  have hd' (m : ℕ) := next_vanish (step_change (m := m) hd)
  have hl : ∀ᶠ m in atTop, ∀ᶠ i in atTop, delta m (d+1) (size S J E) i = 0 := by
    filter_upwards [a,eventually_gt_atTop 0] with m ha hm
    exact size_delta h hm ha (hd' m) he hj
  obtain ⟨c,hc⟩ := step_one hl
  refine ⟨c,?_,hc⟩
  by_contra! hc'
  obtain ⟨m,ha,hm⟩ := (a.and (eventually_gt_atTop k)).exists
  apply size_nonzero h he hj hm hu hn ha (hd' m)
  filter_upwards [step_change (m := m) hc] with i hi
  exact hi.trans_le (mul_nonpos_of_nonneg_of_nonpos (by positivity) hc')

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.size_nonzero
#print axioms KT3.CI.DP.Hilbert.Third.size_positive
