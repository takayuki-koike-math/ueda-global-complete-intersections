import DPTColon

/-! # §2.1. Lifting the ascending chain condition along an auxiliary section -/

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

variable {S : Series X} {J : Levels X} {m : ℕ} {p : X → ℂ}

private theorem finite_columns {Y : Type} (G : ℕ → ℕ → Y)
    (h : ∀ k, ∃ l, ∀ t, l ≤ t → G t k = G l k) (d : ℕ) :
    ∃ l, ∀ k < d, ∀ t, l ≤ t → G t k = G l k := by
  induction d with
  | zero => exact ⟨0,fun k hk => False.elim (Nat.not_lt_zero k hk)⟩
  | succ d ih =>
    obtain ⟨l,hl⟩ := ih
    obtain ⟨r,hr⟩ := h d
    refine ⟨l+r,fun k hk t ht => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · exact (hl k hlt t (by omega)).trans (hl k hlt (l+r) (by omega)).symm
    exact (hr t (by omega)).trans (hr (l+r) (by omega)).symm

private theorem attained (u : ℕ → ℕ) (M : ℕ) (h : ∀ i, u i ≤ M) :
    ∃ l, ∀ i, u i ≤ u l := by
  induction M with
  | zero => exact ⟨0,fun i => (h i).trans (Nat.zero_le _)⟩
  | succ M ih =>
    by_cases ha : ∃ l, u l = M+1
    · obtain ⟨l,hl⟩ := ha
      exact ⟨l,fun i => (h i).trans hl.ge⟩
    exact ih (fun i => by
      have := not_exists.mp ha i
      have := h i
      omega)

/-- After the last equation the quotient vanishes in high degree.
Only finitely many finite-dimensional pieces can change. -/
theorem acc_end (h : IdealOn S J) (he : ∀ᶠ k in atTop, dimQ S J k = 0) :
    ACC S J := by
  intro f hf hi hj
  have hs (k : ℕ) : ∃ l, ∀ t, l ≤ t → f t k = f l k := by
    let _ := S.fin k
    obtain ⟨l,hl⟩ := attained (fun i => Module.finrank ℂ (f i k))
      (Module.finrank ℂ (S.R k)) (fun i => Submodule.finrank_mono ((hi i).le k))
    refine ⟨l,fun t ht => ?_⟩
    let _ := (hi t).finite k
    exact (Submodule.eq_of_le_of_finrank_le (hf ht k) (hl t)).symm
  obtain ⟨d,hd⟩ := eventually_atTop.mp he
  obtain ⟨l,hl⟩ := finite_columns f hs d
  refine ⟨l,fun t ht => funext fun k => ?_⟩
  by_cases hk : k < d
  · exact hl k hk t ht
  let _ := S.fin k
  have eq : J k = S.R k :=
    Submodule.eq_of_le_of_finrank_le (h.le k) (Nat.sub_eq_zero_iff_le.mp (hd k (by omega)))
  exact le_antisymm (((hi t).le k).trans (eq.ge.trans (hj l k))) (hf ht k)

/-- Along a doubly increasing family of ideals, the diagonal controls
the tail. The remaining finitely many columns stabilize separately. -/
private theorem uniform_columns (a : ACC S J) (G : ℕ → ℕ → Levels X)
    (hg : ∀ i t k u, i ≤ t → k ≤ u → G i k ≤ G t u)
    (hi : ∀ i k, IdealOn S (G i k)) (hj : ∀ i k, J ≤ G i k) :
    ∃ l, ∀ t, l ≤ t → ∀ k, G t k = G l k := by
  obtain ⟨d,hd⟩ := a (fun i => G i i) (fun _ _ h => hg _ _ _ _ h h)
    (fun i => hi i i) (fun i => hj i i)
  have hs (k : ℕ) : ∃ l, ∀ t, l ≤ t → G t k = G l k :=
    a (fun i => G i k) (fun _ _ h => hg _ _ _ _ h le_rfl)
      (fun i => hi i k) (fun i => hj i k)
  obtain ⟨r,hr⟩ := finite_columns G hs d
  refine ⟨d+r,fun t ht k => ?_⟩
  by_cases hk : k < d
  · exact (hr k hk t (by omega)).trans (hr k hk (d+r) (by omega)).symm
  refine le_antisymm ?_ (hg _ _ _ _ ht le_rfl)
  calc
    G t k ≤ G (t+k) (t+k) := hg _ _ _ _ (by omega) (by omega)
    _ = G d d := hd _ (by omega)
    _ ≤ G (d+r) k := hg _ _ _ _ (by omega) (by omega)

/-- Stabilize the images of all iterated ideal quotients modulo `p`.
Dividing the remaining difference by `p` lowers the degree by `m`. -/
theorem acc_up (_h : IdealOn S J) (hm : 0 < m) (hp : p ∈ S.R m)
    (a : ACC S (cut S J m p)) : ACC S J := by
  intro f hf hi hj
  let F := fun l k : ℕ => (fun E => colon S E m p)^[k] (f l)
  have step (l k : ℕ) : F l (k+1) = colon S (F l k) m p :=
    Function.iterate_succ_apply' _ _ _
  have hF (l k : ℕ) : IdealOn S (F l k) := by
    induction k with
    | zero => exact hi l
    | succ k ih => rw [step]; exact ih.colon hp
  have h₁ {i t : ℕ} (hit : i ≤ t) (k : ℕ) : F i k ≤ F t k := by
    induction k with
    | zero => exact hf hit
    | succ k ih => rw [step,step]; exact colon_mono ih
  have h₂ (i : ℕ) : Monotone (F i) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [step]
    exact le_colon (hF i k) hp
  have hcut {E E' : Levels X} (hle : E ≤ E') : cut S E m p ≤ cut S E' m p :=
    fun k => sup_le_sup (hle k) le_rfl
  obtain ⟨l,hl⟩ := uniform_columns a (fun i k => cut S (F i k) m p)
    (fun _ t k _ hit hku => hcut ((h₁ hit k).trans (h₂ t hku)))
    (fun i k => (hF i k).cut hp)
    (fun i k => hcut ((hj i).trans (h₂ i (Nat.zero_le k))))
  refine ⟨l,fun t ht => le_antisymm ?_ (hf ht)⟩
  have grade (j : ℕ) : ∀ k, F t k j ≤ F l k j := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro k u hu
      have hv := le_cut S (F t k) m p j hu
      rw [hl t ht k] at hv
      by_cases hlt : j < m
      · rwa [cut_lt hlt] at hv
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hlt)
      obtain ⟨w,hw,he⟩ := cut_add.mp hv
      have hz := (F t k (i+m)).sub_mem hu (h₁ ht k _ he)
      rw [sub_sub_cancel] at hz
      have hw' : w ∈ F t (k+1) i := by
        rw [step]
        exact mem_colon.mpr ⟨hw,hz⟩
      have hw'' := ih i (by omega) (k+1) hw'
      rw [step] at hw''
      exact sub_add_cancel u (p*w) ▸ (F l k (i+m)).add_mem he (mem_colon.mp hw'').2
  exact fun j => grade j 0

end
end KT3.CI.DP.Hilbert.Third

#print axioms KT3.CI.DP.Hilbert.Third.acc_end
#print axioms KT3.CI.DP.Hilbert.Third.acc_up
