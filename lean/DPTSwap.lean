import DPTIdeal

/-! # Interchanging successive non-zero-divisors of positive degrees -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert.Third
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open Tangent AnalyticGeometry KodairaEmbedding



open Filter Set ComplexTangent Down.Bertini
open scoped Topology

variable {X : Type}

variable {S : Series X} {J : Levels X} {m n k : ℕ} {a b u : X → ℂ}


/-- Remove the first equation by descending through the homogeneous degrees. -/
theorem swap_first (h : IdealOn S J) (hm : 0 < m)
    (ha : a ∈ S.R m) (hb : b ∈ S.R n) (h₁ : Regular S J m a)
    (h₂ : Regular S (cut S J m a) n b) : Regular S J n b := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro v hv e
    have hu := h₂ k v hv (le_cut _ _ _ _ _ e)
    by_cases hl : k < m
    · rwa [cut_lt hl] at hu
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hl)
    obtain ⟨w,hw,he⟩ := cut_add.mp hu
    have ht := h.mul hb he
    rw [mul_sub] at ht
    have hq := (J _).sub_mem e ht
    rw [sub_sub_cancel,mul_left_comm b a,Nat.add_right_comm l m n] at hq
    have hw' := ih l (by omega) w hw (h₁ _ _ (S.mul hb hw) hq)
    exact sub_add_cancel v (a*w) ▸ (J _).add_mem he (h.mul ha hw')

theorem swap_second (h : IdealOn S J)
    (hb : b ∈ S.R n) (h₁ : Regular S J m a)
    (h₂ : Regular S (cut S J m a) n b) : Regular S (cut S J n b) m a := by
  intro k v hv e
  by_cases hl : k+m < n
  · rw [cut_lt hl] at e
    exact le_cut _ _ _ _ _ (h₁ _ v hv e)
  obtain ⟨l,he⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hl)
  rw [he] at e
  obtain ⟨w,hw,ew⟩ := cut_add.mp e
  have hcut : b*w ∈ cut S J m a (l+n) := by
    rw [← he]
    exact cut_add.mpr ⟨v,hv,by rw [he,← neg_sub]; exact (J _).neg_mem ew⟩
  have hw' := h₂ _ _ hw hcut
  by_cases hn : l < m
  · rw [cut_lt hn] at hw'
    have he' := (J _).add_mem ew (h.mul hb hw')
    rw [sub_add_cancel,← he] at he'
    exact le_cut _ _ _ _ _ (h₁ _ _ hv he')
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hn)
  obtain ⟨z,hz,ez⟩ := cut_add.mp hw'
  have hh := (J _).add_mem ew (h.mul hb ez)
  rw [mul_sub b w,sub_add_sub_cancel,mul_left_comm b a,← mul_sub,← he] at hh
  have hk : k = t+n := by omega
  subst k
  exact cut_add.mpr ⟨z,hz,h₁ _ _ ((S.R _).sub_mem hv (S.mul hb hz)) hh⟩

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.swap_first
#print axioms KT3.CI.DP.Hilbert.Third.swap_second
