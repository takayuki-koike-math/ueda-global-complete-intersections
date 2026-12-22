import DPTGenericPencil

/-! # §2.1. Choosing the third equation in the pencil modulo the first two -/

open scoped Classical

namespace KT3.CI.DP.Hilbert.Third
noncomputable section

variable {X : Type} {S : Series X} {J : Levels X} (h : IdealOn S J)
    {m : ℕ} {a b : X → ℂ} (ha : a ∈ S.R m) (hb : b ∈ S.R m)

private def rel (S : Series X) (J : Levels X) (k : ℕ) : Submodule ℂ (S.R k) :=
  (J k).comap (S.R k).subtype

private abbrev piece (S : Series X) (J : Levels X) (k : ℕ) := (S.R k) ⧸ rel S J k

private def shift (k : ℕ) : piece S J k →ₗ[ℂ] piece S J (k+m) :=
  let f := ((LinearMap.mul ℂ (X → ℂ) a).comp (S.R k).subtype).codRestrict
    (S.R (k+m)) (fun u => S.mul ha u.property)
  (rel S J k).liftQ ((rel S J (k+m)).mkQ.comp f) (by
    intro u hu
    exact (Submodule.Quotient.mk_eq_zero _).mpr (h.mul ha (show u.val ∈ J k from hu)))

include h ha hb in
/-- The two sections have zero common kernel on the graded quotient.
A single scalar can therefore be chosen in the pencil in every degree. -/
theorem avoid_pair
    (hs : ∀ k, ∀ u ∈ S.R k, a * u ∈ J (k+m) → b * u ∈ J (k+m) → u ∈ J k) :
    ∃ c : ℂ, Regular S J m (a + c • b) := by
  let A := shift h ha
  let B := shift h hb
  have hc (k : ℕ) (v : piece S J k) :
      A (k+m) (B k v) = B (k+m) (A k v) := by
    obtain ⟨u,rfl⟩ := (rel S J k).mkQ_surjective v
    change (rel S J _).mkQ ⟨a * (b * u.val),S.mul ha (S.mul hb u.property)⟩ =
      (rel S J _).mkQ ⟨b * (a * u.val),S.mul hb (S.mul ha u.property)⟩
    exact congrArg _ (Subtype.ext (mul_left_comm _ _ _))
  have hk (k : ℕ) (v : piece S J k) (hv : A k v = 0) (hw : B k v = 0) : v = 0 := by
    obtain ⟨u,rfl⟩ := (rel S J k).mkQ_surjective v
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine hs k u.val u.property ?_ ?_
    · exact (Submodule.Quotient.mk_eq_zero (rel S J (k+m))).mp
        (show (rel S J (k+m)).mkQ ⟨a * u.val,S.mul ha u.property⟩ = 0 from hv)
    exact (Submodule.Quotient.mk_eq_zero (rel S J (k+m))).mp
      (show (rel S J (k+m)).mkQ ⟨b * u.val,S.mul hb u.property⟩ = 0 from hw)
  obtain ⟨c,hi⟩ := pencil_injective (M := piece S J) A B hc hk
  refine ⟨c,?_⟩
  intro k u hu hv
  let v : S.R k := ⟨u,hu⟩
  change v ∈ rel S J k
  apply (Submodule.Quotient.mk_eq_zero _).mp
  apply hi k
  rw [map_zero,LinearMap.add_apply,LinearMap.smul_apply]
  let y : S.R (k+m) := ⟨a*u,S.mul ha hu⟩
  let z : S.R (k+m) := ⟨b*u,S.mul hb hu⟩
  change (rel S J (k+m)).mkQ y + c • (rel S J (k+m)).mkQ z = 0
  rw [← map_smul,← map_add]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [add_mul,smul_mul_assoc] at hv
  exact hv

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.avoid_pair
