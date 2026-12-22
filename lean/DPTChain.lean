import DPTJoint
import DPTGenericSeries

/-! # Passing auxiliary equations through a fundamental equation -/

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


def Chain (S : Series X) (m : ℕ) : ℕ → Levels X → Prop
  | 0, _ => True
  | d+1, I => ∃ a ∈ S.R m, Regular S I m a ∧ Chain S m d (cut S I m a)

theorem change_cut (S : Series X) (J : Levels X) (a b : X → ℂ) (m : ℕ) (c : ℂ) :
    cut S (cut S J m (a + c • b)) m b = cut S (cut S J m a) m b := by
  rw [cut_comm S J m m (a+c • b),cut_comm S J m m a]
  funext k
  by_cases hk : k < m
  · simp only [cut_lt hk]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (le_of_not_gt hk)
  ext v
  rw [cut_add,cut_add]
  refine exists_congr fun w => and_congr_right fun hw => ?_
  have he : c • (b*w) ∈ cut S J m b (i+m) := (cut S J m b _).smul_mem c (cut_mul J b hw)
  rw [add_mul,smul_mul_assoc,← sub_sub]
  exact (Submodule.sub_mem_iff_left _ he)

theorem lose_one (h : IdealOn S J) (hm : 0 < m) {x : X → ℂ} (hx : x ∈ S.R 1)
    (d : ℕ) (hr : Regular S J 1 x) (hp : Chain S m (d+1) J) :
    Chain S m d (cut S J 1 x) := by
  induction d generalizing J with
  | zero => trivial
  | succ d ih =>
    obtain ⟨a,ha,ra,b,hb,rb,hp⟩ := hp
    obtain ⟨c,hc⟩ := avoid_pair (h.cut hx) ha hb (joint h hm ha hb hx ra rb hr)
    let p := a + c • b
    have hP : p ∈ S.R m := (S.R _).add_mem ha ((S.R _).smul_mem c hb)
    refine ⟨p,hP,hc,?_⟩
    rw [cut_comm]
    apply ih (h.cut hP) (swap_second h hP hr hc)
    have rba := swap_first h hm ha hb ra rb
    have rab := swap_second h hb ra rb
    have rpb : Regular S (cut S J m b) m p := by
      intro k v hv e
      have he : c • (b*v) ∈ cut S J m b (k+m) := (cut S J m b _).smul_mem c (cut_mul J b hv)
      unfold p at e
      rw [add_mul,smul_mul_assoc] at e
      exact rab _ _ hv ((Submodule.add_mem_iff_left _ he).mp e)
    refine ⟨b,hb,swap_second h hP rba rpb,?_⟩
    unfold p
    rwa [change_cut]

end
end KT3.CI.DP.Hilbert.Third
#print axioms KT3.CI.DP.Hilbert.Third.change_cut
#print axioms KT3.CI.DP.Hilbert.Third.lose_one
