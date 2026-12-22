import DPTDimensionSecond

/-! # §2.1. Linear growth after the first two fundamental equations in dimension three -/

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
open AnalyticGeometry KodairaEmbedding ComplexTangent Down.Bertini
open CurveIndex Cartier Cartier.Twist

variable {T : Stage}

private theorem eventual_unit_bound (u : ℕ → ℕ)
    (h : ∀ᶠ k in atTop, u (k+1) = 1 + u k) :
    ∃ C : ℕ, ∀ k, u k ≤ k + C := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp h
  let C := ∑ i ∈ Finset.range (a+1), u i
  have hC (k : ℕ) (hk : k ≤ a) : u k ≤ C :=
    Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  refine ⟨C,fun k => ?_⟩
  induction k with
  | zero => simpa using hC 0 (Nat.zero_le _)
  | succ k ih =>
    by_cases hk : a ≤ k
    · rw [ha k hk]
      omega
    exact (hC (k+1) (by omega)).trans (Nat.le_add_left _ _)

variable [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X] [ConnectedSpace T.X]

/-- Compute the second difference with the two-section subsystem, before
making any regularity assertion about the third section. -/
private theorem two_difference (b : T.A.Pure 3) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m)) (hd : Degree.top (S := T) b = 1)
    (s : Fin 3 → sec T.L.sheaf ⊤) (hc : Complete s) :
    ∀ᶠ k : ℕ in atTop, (quotientDim s 2 k : ℂ) = back 2 (hilb T) k := by
  let t : Fin 2 → sec T.L.sheaf ⊤ := ![s 0,s 1]
  have h₁ (k : ℕ) : part t 1 k = part s 1 k := by
    cases k with
    | zero => rfl
    | succ k =>
      have ht := part_step t 0 k
      have hs := part_step s 0 k
      rw [Fin.val_zero,part_zero] at ht hs
      exact ht.trans hs.symm
  have h₂ (k : ℕ) : part t 2 k = part s 2 k := by
    cases k with
    | zero => rfl
    | succ k =>
      have ht : part t 2 (k+1) =
          part t 1 (k+1) ⊔ LinearMap.range (times (s 1) k) := part_step t 1 k
      rw [h₁] at ht
      exact ht.trans (part_step s 1 k).symm
  have hn : s 0 ≠ 0 := by
    have h := hc.nonzero (show (![1,0,0] : H 3) ≠ 0 from
      fun e => one_ne_zero (congrFun e 0 : (1 : ℂ) = 0))
    simpa [Fin.sum_univ_succ] using h
  have ht : RegularCuts t := by
    intro j
    refine Eventually.of_forall fun k => le_antisymm ?_ (part_le_comap t j k)
    fin_cases j
    · change (part t 0 (k+1)).comap (times (s 0) k) ≤ part t 0 k
      rw [part_zero,part_zero,Submodule.comap_bot,
        LinearMap.ker_eq_bot.mpr (times_injective (s 0) hn k)]
    · change (part t 1 (k+1)).comap (times (s 1) k) ≤ part t 1 k
      rw [h₁,h₁]
      exact fun u hu => second_all (r := 1) b hm hp hd s hc k u hu
  filter_upwards [quotient_difference t ht 2 le_rfl] with k hk
  unfold quotientDim at hk ⊢
  rwa [h₂] at hk

/-- The top Euler difference is one, so successive dimensions after two
equations increase by exactly one in high degree. -/
theorem two_bound (b : T.A.Pure 3) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = 2 • Line.cl T.L)
    (hd : Degree.top (S := T) b = 1)
    (s : Fin 3 → sec T.L.sheaf ⊤) (hc : Complete s) :
    ∃ C : ℕ, ∀ k, quotientDim s 2 k ≤ k+C := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (two_difference b hm hp hd s hc)
  obtain ⟨d,hD⟩ := eventually_atTop.mp (high_difference (r := 1) b hm hp he hd)
  apply eventual_unit_bound
  filter_upwards [eventually_ge_atTop (a+d.toNat)] with k hk
  have h : back (2+1) (hilb T) ((k+1 : ℕ) : ℤ) = 1 := hD _ (by omega)
  rw [back,show ((k+1 : ℕ) : ℤ) - 1 = k by omega,← ha _ (by omega),← ha _ (by omega)] at h
  exact_mod_cast sub_eq_iff_eq_add.mp h

end
end KT3.CI.DP.Hilbert

#print axioms KT3.CI.DP.Hilbert.two_bound
