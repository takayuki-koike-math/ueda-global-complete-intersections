import DPFlagTorsion
import ANNS.ChapterIII.ClosedStalkCriterion

/-! # §5. The composite closed embedding of the base curve -/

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

namespace KT3.CI.DP
noncomputable section

open AnalyticGeometry

theorem composite_closed {R S T : LocRingSpC} {f : R ⟶ S} {g : S ⟶ T}
    (hf : ClosedEmbedding.Presentation f) (hg : ClosedEmbedding.Presentation g) :
    ClosedEmbedding.Presentation (f ≫ g) := by
  have he := hg.closed.comp hf.closed
  apply ClosedCriterion.presentation (f ≫ g) he
  intro x
  rw [LocRingSpC.comp_stalk]
  exact (ClosedEmbedding.surjective hf x).comp (ClosedEmbedding.surjective hg (f.val.base x))

namespace Flag

variable {n : ℕ} (F : Flag n)

theorem inclusion_closed (k : ℕ) (hk : k ≤ n) : ClosedEmbedding.Presentation (F.inclusion k hk) := by
  induction k with
  | zero =>
    rw [inclusion]
    refine ⟨Topology.IsClosedEmbedding.id,?_⟩
    intro U s x hx
    exact ⟨U,le_rfl,hx,s,by
      change (𝟙 _ : (F.level 0).A.object ⟶ _).val.c.app (op U) s =
        (F.level 0).A.object.space.presheaf.map (𝟙 (op U)) s
      rw [CategoryTheory.Functor.map_id]
      rfl⟩
  | succ k ih =>
    rw [inclusion]
    exact composite_closed (ih (Nat.le_of_succ_le hk)) (F.step k hk).closed

theorem curve_closed : ClosedEmbedding.Presentation F.curve :=
  F.inclusion_closed n le_rfl

end Flag

end
end KT3.CI.DP

#print axioms KT3.CI.DP.composite_closed
#print axioms KT3.CI.DP.Flag.inclusion_closed
#print axioms KT3.CI.DP.Flag.curve_closed
