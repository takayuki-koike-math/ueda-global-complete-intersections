import DPTSwap

/-! # The first two auxiliary sections have no common kernel after quotienting -/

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

variable {S : Series X} {J : Levels X} {m n k : ℕ} {a b u : X → ℂ}

variable {x : X → ℂ}

theorem joint (h : IdealOn S J) (hm : 0 < m)
    (ha : a ∈ S.R m) (hb : b ∈ S.R m) (hx : x ∈ S.R 1)
    (h₁ : Regular S J m a) (h₂ : Regular S (cut S J m a) m b)
    (h₃ : Regular S J 1 x) (k : ℕ) (u : X → ℂ) (hu : u ∈ S.R k)
    (ea : a*u ∈ cut S J 1 x (k+m)) (eb : b*u ∈ cut S J 1 x (k+m)) :
    u ∈ cut S J 1 x k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨v,hv,ev⟩ := (cut_add (k:=k+j) (m:=1)).mp ea
  obtain ⟨w,hw,ew⟩ := (cut_add (k:=k+j) (m:=1)).mp eb
  have hh := (J _).sub_mem (h.mul ha ew) (h.mul hb ev)
  have e : a*(b*u-x*w)-b*(a*u-x*v) = x*(b*v-a*w) := by ring
  rw [e,Nat.add_right_comm (k+j) 1 (j+1)] at hh
  have hf := h₃ _ _ ((S.R _).sub_mem (S.mul hb hv) (S.mul ha hw)) hh
  have ht := h₂ _ v hv (cut_add.mpr ⟨w,hw,hf⟩)
  cases k with
  | zero =>
    rw [zero_add] at ht ev
    rw [cut_lt (Nat.lt_succ_self j)] at ht
    have he := (J _).add_mem ev (h.mul hx ht)
    rw [sub_add_cancel] at he
    exact le_cut _ _ _ _ _ (h₁ _ _ hu (by rwa [zero_add]))
  | succ k =>
    rw [show k+1+j = k+(j+1) by omega] at ht
    obtain ⟨z,hz,ez⟩ := cut_add.mp ht
    rw [show k+1+j = k+(j+1) by omega] at ev
    have he := (J _).add_mem ev (h.mul hx ez)
    rw [mul_sub x v,sub_add_sub_cancel,mul_left_comm x a,← mul_sub,
      show k+(j+1)+1 = k+1+(j+1) by omega] at he
    exact cut_add.mpr ⟨z,hz,h₁ _ _ ((S.R _).sub_mem hu (S.mul hx hz)) he⟩

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.joint
