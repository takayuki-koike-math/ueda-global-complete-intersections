import DPTColon

/-! # §2.2. Exact dimensions for a homogeneous equation and its ideal quotient -/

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


open Kernel

def qdim (S : Series X) (J : Levels X) (k : ℕ) : ℤ := dimQ S J k

theorem qdim_le (h : IdealOn S E) (he : J ≤ E) (k : ℕ) : qdim S E k ≤ qdim S J k := by
  let _ := h.finite k
  exact Int.ofNat_le.mpr (Nat.sub_le_sub_left (Submodule.finrank_mono (he k)) _)

theorem qdim_strict (h : IdealOn S E) (he : J ≤ E)
    (hu : u ∈ E k) (hn : u ∉ J k) : qdim S E k < qdim S J k := by
  let _ := h.finite k
  have a := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (he k) (fun l => hn (l hu)))
  have b := Submodule.finrank_mono (h.le k)
  unfold qdim dimQ
  omega

theorem colon_eq (h : IdealOn S J) (hp : p ∈ S.R m) (hr : Regular S J m p) :
    colon S J m p = J :=
  le_antisymm (fun k u hu => hr k u hu.1 hu.2) (le_colon h hp)

/-- Multiplication has source the quotient by the ideal quotient and
cokernel the quotient by the new equation. -/
theorem qdim_step (h : IdealOn S J) (hp : p ∈ S.R m) (k : ℕ) :
    qdim S J (k+m) = qdim S (cut S J m p) (k+m) + qdim S (colon S J m p) k := by
  let Q := J (k+m)
  let L := LinearMap.mul ℂ (X → ℂ) p
  let P := cut S J m p (k+m)
  let _ : FiniteDimensional ℂ P := (h.cut hp).finite _
  have hQ : Q ≤ P := le_cut _ _ _ _ _
  have h₁ := map_gap ((h.colon hp).le k) (Q.mkQ.comp L) (fun u hu => by
    rw [LinearMap.comp_apply,← LinearMap.mem_ker,Submodule.ker_mkQ,mem_colon]
    exact (and_iff_right hu).symm)
  have h₂ := map_gap hQ Q.mkQ (fun _ _ => by rw [← LinearMap.mem_ker,Submodule.ker_mkQ])
  have hz : Q.map Q.mkQ = ⊥ := by
    apply le_bot_iff.mp
    rw [Submodule.map_le_iff_le_comap,Submodule.comap_bot,Submodule.ker_mkQ]
  have e : P = Q ⊔ (S.R k).map L := by
    simp only [P,cut,ite_eq_left (Nat.le_add_left _ _),Nat.add_sub_cancel,Q,L]
  conv_lhs at h₂ => rw [e,Submodule.map_sup,hz,bot_sup_eq,← Submodule.map_comp]
  have eq : qdim S (colon S J m p) k = (gap P Q : ℤ) := by
    exact congrArg Nat.cast (h₁.symm.trans h₂)
  rw [eq]
  have a := Submodule.finrank_mono hQ
  have b := Submodule.finrank_mono (show P ≤ S.R (k+m) from (h.cut hp).le _)
  change ((Module.finrank ℂ (S.R (k+m)) - Module.finrank ℂ Q : ℕ) : ℤ) =
    ((Module.finrank ℂ (S.R (k+m)) - Module.finrank ℂ P : ℕ) : ℤ) + (gap P Q : ℤ)
  unfold gap
  omega

theorem qdim_cut (h : IdealOn S J) (hp : p ∈ S.R m) (hr : Regular S J m p) (k : ℕ) :
    qdim S (cut S J m p) (k+m) = qdim S J (k+m) - qdim S J k := by
  have e := qdim_step h hp k
  rw [colon_eq h hp hr] at e
  omega

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.qdim_step
#print axioms KT3.CI.DP.Hilbert.Third.qdim_cut
#print axioms KT3.CI.DP.Hilbert.Third.qdim_strict
