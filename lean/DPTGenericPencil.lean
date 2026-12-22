import DPTSeries

/-! # §2.1. The pencil argument for commuting multiplication maps -/

open scoped Classical

namespace KT3.CI.DP.Hilbert
noncomputable section

variable {M : ℕ → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] {m : ℕ}
    (A B : ∀ i, M i →ₗ[ℂ] M (i+m))
    (hc : ∀ i v, A (i+m) (B i v) = B (i+m) (A i v))
    (hk : ∀ i v, A i v = 0 → B i v = 0 → v = 0)

include hc hk

private theorem pencil_independent (k : ℕ) {T : Set ℂ} (v : T → M k)
    (hv : ∀ z, v z ≠ 0) (he : ∀ z, A k (v z) + z.val • B k (v z) = 0) :
    LinearIndependent ℂ v := by
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | @insert c s hs ih =>
    intro a ha
    have hn (z : T) : B k (v z) ≠ 0 := by
      intro h
      exact hv z (hk k _ (by simpa [h] using he z) h)
    have hr (z : T) : A (k+m) (B k (v z)) + z.val • B (k+m) (B k (v z)) = 0 := by
      rw [hc,← map_smul,← map_add,he,map_zero]
    have step : ∑ z ∈ s, (a z * (c.val-z.val)) • B k (v z) = 0 := by
      have h := congrArg (A k + c.val • B k) ha
      rw [map_sum,map_zero] at h
      have hp (z : T) : (A k + c.val • B k) (a z • v z) = (a z * (c.val-z.val)) • B k (v z) := by
        rw [map_smul,mul_smul,LinearMap.add_apply,LinearMap.smul_apply,sub_smul,
          eq_neg_of_add_eq_zero_left (he z),sub_eq_add_neg,add_comm (-(z.val • B k (v z)))]
      simpa only [hp,Finset.sum_insert hs,sub_self,mul_zero,zero_smul,zero_add] using h
    have hz (z : T) (hz : z ∈ s) : a z = 0 :=
      (mul_eq_zero.mp (ih (k+m) (fun z => B k (v z)) hn hr
        (fun z => a z * (c.val-z.val)) step z hz)).resolve_right
        (sub_ne_zero.mpr (fun e => (ne_of_mem_of_not_mem hz hs).symm (Subtype.ext e)))
    have hsame : ∑ z ∈ s, a z • v z = 0 :=
      Finset.sum_eq_zero fun z hm => by rw [hz z hm,zero_smul]
    rw [Finset.sum_insert hs,hsame,add_zero] at ha
    intro z h
    rcases Finset.mem_insert.mp h with rfl | hm
    · exact (smul_eq_zero.mp ha).resolve_right (hv _)
    exact hz z hm

/-- For each degree, kernel vectors for distinct exceptional parameters are
independent. Outside a countable set the pencil is injective in every degree. -/
theorem pencil_injective [∀ i, FiniteDimensional ℂ (M i)] :
    ∃ z : ℂ, ∀ k, Function.Injective (A k + z • B k) := by
  let T := fun k => {z : ℂ | ¬ Function.Injective (A k + z • B k)}
  have hf (k : ℕ) : (T k).Finite := by
    have h (z : T k) : ∃ x : M k, x ≠ 0 ∧ A k x + z.val • B k x = 0 := by
      by_contra! ht
      exact z.property ((injective_iff_map_eq_zero _).mpr fun x hx =>
        by_contra fun he => ht x he hx)
    choose v hv he using h
    exact Set.finite_coe_iff.mp (pencil_independent A B hc hk k v hv he).finite
  by_contra! hn
  have hall : (⋃ k, T k) = Set.univ := Set.eq_univ_iff_forall.mpr
    fun z => Set.mem_iUnion.mpr (hn z)
  have hct := Set.countable_iUnion (fun k => (hf k).countable)
  rw [hall] at hct
  have : Countable ℂ := Set.countable_univ_iff.mp hct
  exact not_countable Complex.ofReal_injective.countable

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.pencil_injective
