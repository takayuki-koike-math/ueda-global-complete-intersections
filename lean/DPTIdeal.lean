import DPTSeries

/-! # Adjoining a homogeneous equation and swapping consecutive equations -/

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

theorem empty_ideal (S : Series X) : IdealOn S ⊥ :=
  ⟨fun _ => bot_le,fun {_ _ a b} _ (hb : b = 0) => show a*b = 0 by rw [hb,mul_zero]⟩

theorem IdealOn.cut (h : IdealOn S J) (ha : a ∈ S.R m) : IdealOn S (Third.cut S J m a) where
  le k := by
    by_cases h' : k < m
    · rw [cut_lt h']
      exact h.le _
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt h')
    intro v hv
    obtain ⟨w,hw,e⟩ := cut_add.mp hv
    exact sub_add_cancel v (a*w) ▸ (S.R _).add_mem (h.le _ e) (S.mul ha hw)
  mul := by
    intro n k b v hb hv
    by_cases h' : k < m
    · rw [cut_lt h'] at hv
      exact le_cut _ _ _ _ _ (h.mul hb hv)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt h')
    obtain ⟨w,hw,e⟩ := cut_add.mp hv
    rw [Nat.add_right_comm j m n]
    refine cut_add.mpr ⟨b*w,S.mul hb hw,?_⟩
    have ht := h.mul hb e
    rwa [Nat.add_right_comm j m n,mul_sub,mul_left_comm b a] at ht

theorem cut_comm (S : Series X) (J : Levels X) (m n : ℕ) (a b : X → ℂ) :
    cut S (cut S J m a) n b = cut S (cut S J n b) m a := by
  funext k
  unfold cut
  exact sup_right_comm (J k) _ _

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.empty_ideal
#print axioms KT3.CI.DP.Hilbert.Third.IdealOn.cut
#print axioms KT3.CI.DP.Hilbert.Third.cut_comm
