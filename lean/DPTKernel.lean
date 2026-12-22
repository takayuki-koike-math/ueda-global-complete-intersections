import DPTKernelConvex
import DPTGrowth

/-! # §2.1. Regularity of the third equation from the linear dimension bound -/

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

open Kernel

/-- For the third equation the quotient has at most linear growth. The
kernel of multiplication is convex along every sufficiently large shift.
If nonzero, the kernel and the image would both grow without bound by a
regular pair in a high degree. The dimension dichotomy excludes this. -/
theorem third_regular {S : Series X} {J : Levels X} (h : IdealOn S J)
    {z : X → ℂ} (hz : z ∈ S.R 1) (h1 : (1 : X → ℂ) ∈ S.R 0) (hn : z ∉ J 1)
    (hd : ∃ C, ∀ k, dimQ S J k ≤ k + C)
    (hp : ∀ᶠ m in atTop, ∃ p ∈ S.R m, ∃ q ∈ S.R m,
      Regular S J m p ∧ Regular S (cut S J m p) m q) : Regular S J 1 z := by
  let E : Levels X := fun k =>
    S.R k ⊓ (J (k+1)).comap (LinearMap.mul ℂ (X → ℂ) z)
  have hE : IdealOn S E := by
    refine ⟨fun _ => inf_le_left,?_⟩
    intro m k a b ha hb
    refine ⟨S.mul ha hb.1,?_⟩
    change z*(a*b) ∈ J (k+m+1)
    rw [mul_left_comm, Nat.add_right_comm k m 1]
    exact h.mul ha hb.2
  have hJE (k : ℕ) : J k ≤ E k := fun _ hw => ⟨h.le k hw,h.mul hz hw⟩
  have reg {m : ℕ} {p : X → ℂ} (rp : Regular S J m p) : Regular S E m p := by
    intro k u hu hh
    have he : z*(p*u) ∈ J (k+m+1) := hh.2
    rw [mul_left_comm, Nat.add_right_comm k m 1] at he
    exact ⟨hu,rp (k+1) (z*u) (S.mul hz hu) he⟩
  let K := fun k => gap (E k) (J k)
  have heq (k : ℕ) : K k + gap (S.R k) (E k) = dimQ S J k := by
    let _ := hE.finite k
    let _ := S.fin k
    have ha := Submodule.finrank_mono (hJE k)
    have hb := Submodule.finrank_mono (hE.le k)
    unfold K gap dimQ
    omega
  obtain ⟨C,hC⟩ := hd
  have dich : (∃ B : ℕ, ∀ k, K k ≤ B) ∨ (∃ B : ℕ, ∀ k, k ≤ K k + B) := by
    refine growth_dichotomy K C (fun k => ?_) ?_
    · exact (Nat.le_add_right _ _).trans ((heq k).le.trans (hC k))
    filter_upwards [hp] with m hm
    obtain ⟨p,hp',q,hq,rp,rq⟩ := hm
    exact convex h hE hJE hp' hq rp (reg rp) rq
  intro k u hu he
  by_contra hnu
  have huE : u ∈ E k := ⟨hu,he⟩
  obtain ⟨m,hm,p,hp',q,hq,rp,rq⟩ := ((eventually_ge_atTop (k+2)).and hp).exists
  rcases dich with ⟨B,hB⟩ | ⟨B,hB⟩
  · have hu' : u ∉ cut S J m p k := by rwa [cut_lt (by omega : k < m)]
    have hl := lower h hE hJE hp' hq rp huE (fun t => (outside hq rq hu hu' t).2) (B+1)
    exact Nat.not_succ_le_self B (hl.trans (hB _))
  · have hz' : z ∉ cut S J m p 1 := by rwa [cut_lt (by omega : 1 < m)]
    have move {i : ℕ} {w : X → ℂ} (hw : w ∈ cut S E m p i) :
        z*w ∈ cut S J m p (i+1) := by
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hw
      have hb' : b ∈ cut S J m p i :=
        Submodule.mem_sup.mpr ⟨0,(J i).zero_mem,_,hb,zero_add _⟩
      rw [mul_add]
      exact (cut S J m p _).add_mem (le_cut _ _ _ _ _ ha.2) ((h.cut hp').mul hz hb')
    have ho (t : ℕ) : q^t * (1 : X → ℂ) ∉ cut S E m p (0+t*m) := by
      intro ht
      rw [mul_one,Nat.zero_add] at ht
      apply (outside hq rq hz hz' t).2
      rw [Nat.add_comm 1, mul_comm (q^t) z]
      exact move ht
    have hR : IdealOn S S.R := ⟨fun _ => le_rfl, fun ha hb => S.mul ha hb⟩
    have hi := lower hE hR hE.le hp' hq (reg rp) h1 ho (B+C+1)
    let i := 0+(B+C+1)*m
    have he' := heq i
    have hu' := hC i
    have hb := hB i
    change B+C+1 ≤ gap (S.R i) (E i) at hi
    omega

end
end KT3.CI.DP.Hilbert.Third

#print axioms KT3.CI.DP.Hilbert.Third.third_regular
