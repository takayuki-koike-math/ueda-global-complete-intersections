import DPTKernelRank
import DPTIdeal

/-! # §2.1. Convexity and lower bounds for the dimensions of the kernel -/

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

namespace Kernel

variable {S : Series X} {J E : Levels X} {m k : ℕ} {p q : X → ℂ}

private theorem slice_eq (hE : IdealOn S E) (hJE : ∀ i, J i ≤ E i)
    (hp : p ∈ S.R m) (rp : Regular S E m p) (k : ℕ) :
    E (k+m) ⊓ cut S J m p (k+m) = J (k+m) ⊔ (E k).map (LinearMap.mul ℂ (X → ℂ) p) := by
  refine le_antisymm ?_ (sup_le (le_inf (hJE _) (le_cut _ _ _ _ _)) ?_)
  · rintro u ⟨hu,ht⟩
    obtain ⟨v,hv,he⟩ := cut_add.mp ht
    have hv' : p*v ∈ E (k+m) := by
      have := (E (k+m)).sub_mem hu (hJE _ he)
      rwa [sub_sub_cancel] at this
    exact Submodule.mem_sup.mpr ⟨_,he,_,⟨v,rp k v hv hv',rfl⟩,sub_add_cancel _ _⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨hE.mul hp hv,cut_mul J p (hE.le k hv)⟩

/-- If multiplication by `p` is regular modulo both ideals, its image in
`E/J` is the intersection with its image in the ambient quotient.
Regularity of `q` on the ambient cut therefore controls the next gain. -/
theorem convex (hJ : IdealOn S J) (hE : IdealOn S E) (hJE : ∀ i, J i ≤ E i)
    (hp : p ∈ S.R m) (hq : q ∈ S.R m)
    (rp : Regular S J m p) (re : Regular S E m p)
    (rq : Regular S (cut S J m p) m q) (k : ℕ) :
    gap (E k) (J k) ≤ gap (E (k+m)) (J (k+m)) ∧
    gap (E (k+m)) (J (k+m)) + gap (E (k+m)) (J (k+m)) ≤
      gap (E k) (J k) + gap (E (k+m+m)) (J (k+m+m)) := by
  let F : Levels X := fun i => E i ⊓ cut S J m p i
  have hF : IdealOn S F := by
    refine ⟨fun i => inf_le_left.trans (hE.le i),?_⟩
    intro n i a b ha hb
    exact ⟨hE.mul ha hb.1,(hJ.cut hp).mul ha hb.2⟩
  have leF (i : ℕ) : F i ≤ E i := inf_le_left
  have leJ (i : ℕ) : J i ≤ F i := le_inf (hJE _) (le_cut _ _ _ _ _)
  have eq (i : ℕ) : gap (E i) (J i) = gap (F (i+m)) (J (i+m)) := by
    unfold F
    rw [slice_eq hE hJE hp re]
    exact (layer_rank hJ hE hJE hp (fun u hu => rp i u (hE.le i hu))).1
  have mono (i : ℕ) : gap (E i) (J i) ≤ gap (E (i+m)) (J (i+m)) :=
    (layer_rank hJ hE hJE hp (fun u hu => rp i u (hE.le i hu))).2.1
  have diff (i : ℕ) : gap (E (i+m)) (J (i+m)) =
      gap (E i) (J i) + gap (E (i+m)) (F (i+m)) := by
    let _ := hF.finite (i+m)
    let _ := hE.finite (i+m)
    have h₁ := Submodule.finrank_mono (leJ (i+m))
    have h₂ := Submodule.finrank_mono (leF (i+m))
    rw [eq i]
    unfold gap
    omega
  have rg (u : X → ℂ) (hu : u ∈ E (k+m)) (hu' : q*u ∈ F (k+m+m)) :
      u ∈ F (k+m) := ⟨hu,rq _ _ (hE.le _ hu) hu'.2⟩
  have h₃ := (layer_rank hF hE leF hq rg).2.1
  have h₄ := diff k
  have h₅ := diff (k+m)
  exact ⟨mono k,by omega⟩

/-- A section outside the cut remains outside after multiplication by any
power of the second regular section. -/
theorem outside {w : X → ℂ} (hq : q ∈ S.R m)
    (rq : Regular S (cut S J m p) m q)
    (hw : w ∈ S.R k) (hn : w ∉ cut S J m p k) (t : ℕ) :
    q^t*w ∈ S.R (k+t*m) ∧ q^t*w ∉ cut S J m p (k+t*m) := by
  induction t with
  | zero => simpa using And.intro hw hn
  | succ t ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, pow_succ',mul_assoc]
    exact ⟨S.mul hq ih.1,mt (rq _ _ ih.1) ih.2⟩

/-- Each new multiple outside the cut contributes at least one dimension. -/
theorem lower (hJ : IdealOn S J) (hE : IdealOn S E) (hJE : ∀ i, J i ≤ E i)
    (hp : p ∈ S.R m) (hq : q ∈ S.R m) (rp : Regular S J m p)
    {w : X → ℂ} (hw : w ∈ E k)
    (hn : ∀ t : ℕ, q^t*w ∉ cut S J m p (k+t*m)) (t : ℕ) :
    t ≤ gap (E (k+t*m)) (J (k+t*m)) := by
  have he (i : ℕ) : q^i*w ∈ E (k+i*m) := by
    induction i with
    | zero => simpa using hw
    | succ i ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, pow_succ',mul_assoc]
      exact hE.mul hq ih
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    have he' := he (t+1)
    have hn' := hn (t+1)
    rw [Nat.succ_mul, ← Nat.add_assoc] at he' hn' ⊢
    exact Nat.succ_le_of_lt (ih.trans_lt ((layer_rank hJ hE hJE hp
      (fun u hu => rp (k+t*m) u (hE.le _ hu))).2.2 _ he' hn'))

end Kernel

end
end KT3.CI.DP.Hilbert.Third

#print axioms KT3.CI.DP.Hilbert.Third.Kernel.convex
#print axioms KT3.CI.DP.Hilbert.Third.Kernel.outside
#print axioms KT3.CI.DP.Hilbert.Third.Kernel.lower
