import DPBertiniComplete
import DPGenericIsolated

/-! # An isolated simple base point determines the dimension of the complete system -/
open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle AnalyticGeometry.Cartier.Pullback
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down
noncomputable section

open AnalyticGeometry
namespace Bertini

variable {T : Stage} {n m r N : ℕ} {x : T.X} {U : Opens T.X}


open HolBundle.Presentation HolBundle.Presentation.Hodge Tangent KodairaEmbedding

variable (b : T.A.Pure (N+1))

theorem Complete.size {s : Fin n → sec T.L.sheaf ⊤} (h : Complete s)
    (hx : Base T x) (hi : ∀ᶠ y in 𝓝 x, Base T y → y = x)
    (hs : Simple b x) : n = N+1 := by
  obtain ⟨W,hw,⟨a⟩⟩ := slice_frame T.L.rank x
  let c := b.coord x
  have hc : x ∈ c.source := b.mem x
  have hf : AnalyticAt ℂ (components s a ∘ c.symm) (c x) :=
    (Atlas.good_iff (b.admitted x) hc).mp (components_good s a hw)
  have hz : components s a x = 0 :=
    funext fun i => (Strict.zero_iff s a hw i).mp (h.base_iff.mp hx i)
  refine isolated_dimension hf (h.onto b hx hs a hw) ?_
  filter_upwards [c.open_target.eventually_mem (c.map_source hc),
    (c.tendsto_symm hc).eventually (W.isOpen.eventually_mem hw),
    (c.tendsto_symm hc).eventually hi] with z ht hu hi'
  intro e
  change components s a (c.symm z) = components s a (c.symm (c x)) at e
  rw [c.left_inv hc,hz] at e
  have he := hi' (h.base_iff.mpr fun i =>
    (Strict.zero_iff s a hu i).mpr (congrFun e i))
  exact (c.right_inv ht).symm.trans (congrArg c he)

/-- The geometric information in Kuznetsov–Prokhorov, Proposition 2.2(ii),
in the degree-one case. DPTAll derives this condition from the polarization. -/
def PointCondition : Prop :=
  ∃ p : T.X, (∀ x, Base T x ↔ x = p) ∧ Simple b p

variable [CompactSpace T.X] [T2Space T.X]

theorem PointCondition.dimension (h : PointCondition b) :
    Module.finrank ℂ (Global T.L) = N+1 := by
  obtain ⟨s,hs⟩ := Hilbert.sections_of_finrank (T := T) rfl
  obtain ⟨p,hp,hj⟩ := h
  exact Complete.size b (s := s) hs ((hp p).mpr rfl)
    (Eventually.of_forall fun y => (hp y).mp) hj

theorem PointCondition.system (h : PointCondition b) :
    ∃ s : Fin (N+1) → sec T.L.sheaf ⊤, Complete s ∧ TransverseBase b s := by
  obtain ⟨s,hs⟩ := Hilbert.sections_of_finrank (T := T) (h.dimension b)
  obtain ⟨p,hp,hj⟩ := h
  refine ⟨s,hs,Complete.transverse hs b ?_⟩
  intro y hy
  rwa [(hp y).mp hy]

end Bertini
end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Bertini.Complete.size
#print axioms KT3.CI.DP.Down.Bertini.PointCondition.dimension
#print axioms KT3.CI.DP.Down.Bertini.PointCondition.system
