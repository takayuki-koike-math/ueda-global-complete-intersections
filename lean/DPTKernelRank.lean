import DPTSeries

/-! # §2.2. Ranks of multiplication on subspaces of the graded pieces -/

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

def dimQ (S : Series X) (J : Levels X) (k : ℕ) : ℕ :=
  Module.finrank ℂ ↥(S.R k) - Module.finrank ℂ ↥(J k)

theorem IdealOn.finite {S : Series X} {J : Levels X} (h : IdealOn S J) (k : ℕ) :
    FiniteDimensional ℂ (J k) :=
  FiniteDimensional.of_injective (Submodule.inclusion (h.le k))
    (Submodule.inclusion_injective _)

namespace Kernel

def gap (A I : Layer X) : ℕ := Module.finrank ℂ A - Module.finrank ℂ I

theorem map_gap {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    {A I : Layer X} [FiniteDimensional ℂ A] (hi : I ≤ A)
    (f : (X → ℂ) →ₗ[ℂ] Y) (hf : ∀ x ∈ A, f x = 0 ↔ x ∈ I) :
    Module.finrank ℂ (A.map f) = gap A I := by
  have he := (f.comp A.subtype).finrank_range_add_finrank_ker
  have hk : LinearMap.ker (f.comp A.subtype) = I.comap A.subtype :=
    Submodule.ext fun x => hf x x.property
  have hd : Module.finrank ℂ (I.comap A.subtype) = Module.finrank ℂ I := by
    have e := LinearMap.finrank_range_of_inj
      (f := A.subtype.comp (I.comap A.subtype).subtype)
      (A.subtype_injective.comp (I.comap A.subtype).subtype_injective)
    rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.map_comap_eq,
      Submodule.range_subtype, inf_eq_right.mpr hi] at e
    exact e.symm
  rw [hk, hd, LinearMap.range_comp, Submodule.range_subtype] at he
  unfold gap
  omega

variable {S : Series X} {J E : Levels X} {m k : ℕ} {p : X → ℂ}

/-- Compare the source with the image of multiplication modulo the ideal.
A target section outside the cut makes the inequality strict. -/
theorem layer_rank (hJ : IdealOn S J) (hE : IdealOn S E)
    (hJE : ∀ i, J i ≤ E i) (hp : p ∈ S.R m)
    (hr : ∀ u ∈ E k, p*u ∈ J (k+m) → u ∈ J k) :
    gap (E k) (J k) = gap (J (k+m) ⊔ (E k).map (LinearMap.mul ℂ (X → ℂ) p)) (J (k+m)) ∧
    gap (E k) (J k) ≤ gap (E (k+m)) (J (k+m)) ∧
    (∀ w ∈ E (k+m), w ∉ cut S J m p (k+m) →
      gap (E k) (J k) < gap (E (k+m)) (J (k+m))) := by
  let A := E k
  let I := J k
  let B := E (k+m)
  let Q := J (k+m)
  let L := LinearMap.mul ℂ (X → ℂ) p
  let P := Q ⊔ A.map L
  let _ : FiniteDimensional ℂ A := hE.finite k
  let _ : FiniteDimensional ℂ B := hE.finite _
  have hQ : Q ≤ P := le_sup_left
  have hB : P ≤ B :=
    sup_le (hJE _) (Submodule.map_le_iff_le_comap.mpr fun _ hu => hE.mul hp hu)
  let _ : FiniteDimensional ℂ P := FiniteDimensional.of_injective (Submodule.inclusion hB)
    (Submodule.inclusion_injective _)
  have he : gap A I = gap P Q := by
    have h₁ := map_gap (hJE k) (Q.mkQ.comp L) (fun u hu => by
      rw [LinearMap.comp_apply, ← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact ⟨hr u hu,fun hi => hJ.mul hp hi⟩)
    have h₂ := map_gap hQ Q.mkQ (fun _ _ => by rw [← LinearMap.mem_ker, Submodule.ker_mkQ])
    have hz : Q.map Q.mkQ = ⊥ := by
      apply le_bot_iff.mp
      rw [Submodule.map_le_iff_le_comap,Submodule.comap_bot,Submodule.ker_mkQ]
    unfold P at h₂
    rw [Submodule.map_sup,hz,bot_sup_eq,← Submodule.map_comp] at h₂
    exact h₁.symm.trans h₂
  refine ⟨he,he.trans_le (Nat.sub_le_sub_right (Submodule.finrank_mono hB) _),?_⟩
  intro w hw hn
  have hl : P < B := lt_of_le_not_ge hB (fun hb => hn (by
    rw [cut,ite_eq_left (Nat.le_add_left _ _),Nat.add_sub_cancel]
    exact (sup_le_sup_left (Submodule.map_mono (hE.le k)) Q) (hb hw)))
  have h₁ := Submodule.finrank_lt_finrank_of_lt hl
  have h₂ := Submodule.finrank_mono hQ
  change gap A I < gap B Q
  rw [he]
  unfold gap
  omega

end Kernel

end
end KT3.CI.DP.Hilbert.Third

#print axioms KT3.CI.DP.Hilbert.Third.IdealOn.finite
#print axioms KT3.CI.DP.Hilbert.Third.Kernel.layer_rank
