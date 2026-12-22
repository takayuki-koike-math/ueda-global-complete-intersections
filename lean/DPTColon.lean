import DPTChain
import DPTKernel

/-! # §2.1. Ideal quotients by a homogeneous section -/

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

/-- Degreewise ideal quotient by a section of degree `m`. -/
def colon (S : Series X) (E : Levels X) (m : ℕ) (p : X → ℂ) : Levels X :=
  fun k => S.R k ⊓ (E (k+m)).comap (LinearMap.mul ℂ (X → ℂ) p)

/-- Ascending chains of homogeneous ideals containing `J` stabilize. -/
def ACC (S : Series X) (J : Levels X) : Prop :=
  ∀ f : ℕ → Levels X, Monotone f → (∀ l, IdealOn S (f l)) → (∀ l, J ≤ f l) →
    ∃ l, ∀ t, l ≤ t → f t = f l

variable {S : Series X} {E E' : Levels X} {m k : ℕ} {p u : X → ℂ}

theorem mem_colon : u ∈ colon S E m p k ↔ u ∈ S.R k ∧ p*u ∈ E (k+m) := Iff.rfl

theorem IdealOn.colon (h : IdealOn S E) (_hp : p ∈ S.R m) :
    IdealOn S (Third.colon S E m p) := by
  refine ⟨fun _ => inf_le_left,?_⟩
  intro n j a b ha hb
  refine mem_colon.mpr ⟨S.mul ha hb.1,?_⟩
  rw [mul_left_comm, Nat.add_right_comm j n m]
  exact h.mul ha hb.2

theorem le_colon (h : IdealOn S E) (hp : p ∈ S.R m) : E ≤ colon S E m p :=
  fun k _ hu => mem_colon.mpr ⟨h.le k hu,h.mul hp hu⟩

theorem colon_mono (hle : E ≤ E') : colon S E m p ≤ colon S E' m p :=
  fun _ _ hu => mem_colon.mpr ⟨hu.1,hle _ hu.2⟩

end
end KT3.CI.DP.Hilbert.Third

#print axioms KT3.CI.DP.Hilbert.Third.mem_colon
#print axioms KT3.CI.DP.Hilbert.Third.IdealOn.colon
#print axioms KT3.CI.DP.Hilbert.Third.le_colon
#print axioms KT3.CI.DP.Hilbert.Third.colon_mono
