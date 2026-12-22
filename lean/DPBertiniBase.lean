import DPBertiniBaire
import DPGenericRows

/-! # Bertini for a finite linear system with a transverse base locus -/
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


variable (b : T.A.Pure N) (s : Fin n → sec T.L.sheaf ⊤)

/-- Only the common zeros of the initial system require a rank assumption. -/
def TransverseBase : Prop := ∀ x, (∀ i, x ∈ Strict.zeroSet s i) → RegularAt b s x

theorem at_base (h : TransverseBase b s) {A : Fin m → H n} (hA : RowRank A)
    (hx : ∀ i, x ∈ Strict.zeroSet s i) : RegularAt b (combine s A) x := by
  obtain ⟨U,a,hu,hd⟩ := h x hx
  have hz : components s a x = 0 := funext fun i => (Strict.zero_iff s a hu i).mp (hx i)
  refine ⟨U,a,hu,fun _ => ?_⟩
  rw [((local_formula s A a hu).comp_tendsto ((b.coord x).tendsto_symm (b.mem x))).fderiv_eq]
  exact hA.fderiv_comp (hd hz)

variable [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X]

theorem dense_goodOn (h : TransverseBase b s) {C : Fin m → H n} (hC : RowRank C) :
    Dense (goodOn b s m univ) := by
  have hm := isMeagre_iUnion (fun k => exceptional b s m k)
  have hd := (dense_rowRank_of_nonempty hC).inter_of_isOpen_left
    (dense_of_mem_residual hm) (isOpen_rowRank m n)
  apply hd.mono
  rintro A ⟨hA,ha⟩ x _
  by_cases hx : ∀ i, x ∈ Strict.zeroSet s i
  · exact at_base b s h hA hx
  obtain ⟨k,hk⟩ := not_forall.mp hx
  have hg : A ∈ goodOn b s m (Strict.zeroSet s k)ᶜ :=
    Classical.byContradiction fun hn => ha (mem_iUnion.mpr ⟨k,hn⟩)
  exact hg x hk

end Bertini
end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Bertini.at_base
#print axioms KT3.CI.DP.Down.Bertini.dense_goodOn
