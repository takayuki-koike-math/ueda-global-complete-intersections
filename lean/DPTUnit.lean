import DPTSizePositive

/-! # §2.1. Cancellation from the degree-one condition on successive sections -/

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


/-- The kernel and the image are homogeneous ideals in the previous
quotient. Their dimensions add up in each degree after shifting the
image by one. If both were nonzero their top differences would be
positive integers adding up to one. -/
theorem unit_regular (h : IdealOn S J) (hp : p ∈ S.R 1) (hn : p ∉ J 1)
    (h1 : (1 : X → ℂ) ∈ S.R 0)
    (hd : ∀ᶠ i in atTop, delta 1 d (qdim S J) i = 1)
    (a : ∀ᶠ m in atTop, Chain S m (d+1) J) : Regular S J 1 p := by
  intro k u hu hpu
  by_contra hnu
  have him : p ∈ cut S J 1 p (0+1) := by simpa using cut_mul (m := 1) J p h1
  obtain ⟨c,hc,hker⟩ := size_positive h (h.colon hp) (le_colon h hp)
    (mem_colon.mpr ⟨hu,hpu⟩) hnu hd a
  obtain ⟨e,he,him'⟩ := size_positive h (h.cut hp) (le_cut _ _ _ _) him hn hd a
  have im : (fun i => size S J (cut S J 1 p) (i+1)) = qdim S (colon S J 1 p) := by
    funext i
    unfold size
    exact sub_eq_iff_eq_add'.mpr (qdim_step h hp i)
  obtain ⟨N,hN⟩ := eventually_atTop.mp him'
  obtain ⟨i,hi,hk,hl⟩ := ((eventually_ge_atTop N).and (hker.and hd)).exists
  have hi' := hN (i+1) (by omega)
  rw [← dshift,im] at hi'
  unfold size at hk
  rw [dsub,hl,hi'] at hk
  omega

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.unit_regular
