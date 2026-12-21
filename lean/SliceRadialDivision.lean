import JetVanishBlocks

/-! # Division by a coordinate on the homogeneous blocks of ANNS

The quotient is obtained by shifting exponents by one. Subtracting the
restriction to the coordinate hyperplane isolates exactly the monomials
divisible by this coordinate.
-/
open ANNS.ChapterIII.Hardy Filter
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace KT3.CI.Radial
noncomputable section
variable {ι : Type} [Fintype ι]

def bump (a : ι) : ι → ℕ := fun l => if l = a then 1 else 0
def wipe (a : ι) (v : ι → ℂ) : ι → ℂ := fun l => if l = a then 0 else v l

theorem shift_sum (a : ι) (k : ι → ℕ) : ∑ l, (k + bump a) l = (∑ l, k l) + 1 := by
  simp [bump,Finset.sum_add_distrib]

theorem shift_mem (a : ι) {d : ℕ} {k : ι → ℕ} (h : k ∈ indices ι d) :
    k + bump a ∈ indices ι (d+1) := by
  rw [mem_indices,shift_sum,mem_indices.mp h]

theorem shift_mono (a : ι) (k : ι → ℕ) (v : ι → ℂ) :
    mono (k + bump a) (WithLp.toLp 2 v) = mono k (WithLp.toLp 2 v) * v a := by
  simp only [mono,Pi.add_apply,pow_add,Finset.prod_mul_distrib]
  congr 1
  change (∏ l, v l ^ bump a l) = v a
  rw [Finset.prod_eq_single a]
  · simp [bump]
  · intro l _ hl
    simp [bump,hl]
  · simp

theorem shift_diff (c : (ι → ℕ) → ℂ) (d : ℕ) (a : ι) (v : ι → ℂ) :
    block c (d+1) (WithLp.toLp 2 v) - block c (d+1) (WithLp.toLp 2 (wipe a v)) =
      block (fun k => c (k + bump a)) d (WithLp.toLp 2 v) * v a := by
  let s := (indices ι d).image fun k => k + bump a
  have sub : s ⊆ indices ι (d+1) := by
    intro k hk
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hk
    exact shift_mem a hl
  have hz (k : ι → ℕ) (hk : k ∈ indices ι (d+1)) (hs : k ∉ s) : k a = 0 := by
    by_contra h
    have he : k - bump a + bump a = k := by
      funext l
      simp only [Pi.add_apply,Pi.sub_apply]
      apply Nat.sub_add_cancel
      by_cases hl : l = a
      · simpa only [hl,bump,ite_true] using Nat.one_le_iff_ne_zero.mpr h
      · simp [bump,hl]
    apply hs
    refine Finset.mem_image.mpr ⟨k - bump a,?_,he⟩
    rw [mem_indices]
    exact Nat.add_right_cancel ((shift_sum a (k - bump a)).symm.trans (by
      rw [he,mem_indices.mp hk]))
  unfold block
  rw [← Finset.sum_sub_distrib,← Finset.sum_subset sub (by
    intro k hk hs
    have eq : mono k (WithLp.toLp 2 v) = mono k (WithLp.toLp 2 (wipe a v)) := by
      refine Finset.prod_congr rfl fun l _ => ?_
      change v l ^ k l = wipe a v l ^ k l
      by_cases hl : l = a
      · rw [hl,hz _ hk hs,pow_zero,pow_zero]
      · simp only [wipe,ite_eq_right hl]
    rw [eq,sub_self]),Finset.sum_mul]
  unfold s
  rw [Finset.sum_image (by
    intro x _ y _ h
    exact add_right_cancel h)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [shift_mono,shift_mono,show wipe a v a = 0 from ite_eq_left rfl,mul_zero,
    mul_zero,sub_zero,mul_assoc]

theorem block_continuous (c : (ι → ℕ) → ℂ) (d : ℕ) :
    Continuous (fun b : ι → ℂ => block c d (WithLp.toLp 2 b)) := by
  refine continuous_finsetSum _ fun k _ => continuous_const.mul ?_
  exact continuous_finsetProd _ fun l _ => (continuous_apply l).pow _

omit [Fintype ι] in
theorem extend_off (a : ι) {f g : (ι → ℂ) → ℂ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ b, b a ≠ 0 → f b = g b) (b : ι → ℂ) : f b = g b := by
  by_cases h : b a = 0
  · let z : ℂ → ι → ℂ := fun t l => if l = a then t else b l
    have ht : Tendsto z (𝓝[≠] 0) (𝓝 b) := by
      apply tendsto_pi_nhds.mpr
      intro l
      by_cases hl : l = a
      · simp only [z,hl,ite_true,h]
        exact tendsto_id.mono_left nhdsWithin_le_nhds
      · simp only [z,ite_eq_right hl]
        exact tendsto_const_nhds
    refine tendsto_nhds_unique ((hf.continuousAt.tendsto.comp ht).congr' ?_)
      (hg.continuousAt.tendsto.comp ht)
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact he (z t) (by simpa only [z,ite_true] using (show t ≠ 0 from ht'))
  exact he b h

end
end KT3.CI.Radial

#print axioms KT3.CI.Radial.shift_sum
#print axioms KT3.CI.Radial.shift_mem
#print axioms KT3.CI.Radial.shift_mono
#print axioms KT3.CI.Radial.shift_diff
#print axioms KT3.CI.Radial.block_continuous
#print axioms KT3.CI.Radial.extend_off
