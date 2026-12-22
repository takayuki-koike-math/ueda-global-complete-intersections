import DPKPSurface

/-! # Section images and homogeneous ideals for the third equation -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert.Third
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open Tangent AnalyticGeometry KodairaEmbedding



open Filter Set ComplexTangent Down.Bertini
open scoped Topology

variable {X : Type}

abbrev Layer (X : Type) := Submodule ℂ (X → ℂ)
abbrev Levels (X : Type) := ℕ → Layer X

/-- Images of the powers of the polarization, in fixed fibre frames. -/
structure Series (X : Type) where
  R : Levels X
  fin (k : ℕ) : FiniteDimensional ℂ (R k)
  mul {m k : ℕ} {a b : X → ℂ} : a ∈ R m → b ∈ R k → a*b ∈ R (k+m)

attribute [instance] Series.fin

variable (S : Series X)

structure IdealOn (J : Levels X) : Prop where
  le : ∀ k, J k ≤ S.R k
  mul : ∀ {m k : ℕ} {a b : X → ℂ}, a ∈ S.R m → b ∈ J k → a*b ∈ J (k+m)

/-- Non-zero-divisor condition in each graded piece. -/
def Regular (J : Levels X) (m : ℕ) (a : X → ℂ) : Prop :=
  ∀ k, ∀ u ∈ S.R k, a*u ∈ J (k+m) → u ∈ J k

def cut (J : Levels X) (m : ℕ) (a : X → ℂ) : Levels X :=
  fun k => J k ⊔ Submodule.map (LinearMap.mul ℂ (X → ℂ) a) (if m ≤ k then S.R (k-m) else ⊥)

variable {S} {J : Levels X} {m k : ℕ} {a u : X → ℂ}

theorem cut_add : u ∈ cut S J m a (k+m) ↔ ∃ w ∈ S.R k, u - a*w ∈ J (k+m) := by
  rw [cut,ite_eq_left (Nat.le_add_left _ _),Nat.add_sub_cancel,Submodule.mem_sup]
  constructor
  · rintro ⟨v,hv,_,⟨w,hw,rfl⟩,rfl⟩
    exact ⟨w,hw,by simpa⟩
  rintro ⟨w,hw,h⟩
  exact ⟨_,h,_,⟨w,hw,rfl⟩,sub_add_cancel _ _⟩

theorem cut_lt (h : k < m) : cut S J m a k = J k := by
  simp [cut,not_le.mpr h]

theorem le_cut (S : Series X) (J : Levels X) (m : ℕ) (a : X → ℂ) (k : ℕ) :
    J k ≤ cut S J m a k := le_sup_left

theorem cut_mul (J : Levels X) (a : X → ℂ) (hu : u ∈ S.R k) :
    a*u ∈ cut S J m a (k+m) :=
  cut_add.mpr ⟨u,hu,by simp⟩

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.cut_add
#print axioms KT3.CI.DP.Hilbert.Third.cut_lt
#print axioms KT3.CI.DP.Hilbert.Third.le_cut
#print axioms KT3.CI.DP.Hilbert.Third.cut_mul
