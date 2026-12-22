import DPPositive
import DPPositiveAdjunction
import ANNS.ChapterIII.AdjunctionPull
import ANNS.ChapterIII.CurveCanonicalTypes

/-! # §5. Positivity, anticanonical classes and the base curve along the flag

Here V 0 is the original curve and V (Fin.last r) is the original del
Pezzo manifold. Unlike the strict-transform induction, all the way down
we restrict the original polarization. The case of index zero gives
the trivial canonical line directly on the curve.
-/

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

open AnalyticGeometry KodairaEmbedding

theorem Cut.positive {S T : Stage} {d : ℕ} (C : Cut S T d)
    (h : T.L.data.Metric) (hp : h.IsPositive) :
    ∃ m : S.L.data.Metric, m.IsPositive := by
  let g := ResidueStalks.immersion C.closed
  have he : C.i = Atlas.morphism g.regular := Atlas.unique g.regular (fun _ => rfl)
  have hu : Isomorphic (T.L.data.pullObject g.regular) S.L := by
    apply (Line.eq_iff _ _).mp
    rw [← Adjunction.pull_class,← he]
    exact C.line
  obtain ⟨u⟩ := hu
  exact ⟨_,MetricTransfer.positive g u h hp⟩

variable {r : ℕ} (V : Fin (r+1) → Stage) (b : ∀ j, (V j).A.Pure (j.val+1))
    (cuts : ∀ j : Fin r, Cut (V j.castSucc) (V j.succ) (j.val+1))

include cuts

theorem stage_nonempty [Nonempty (V 0).X] (j : Fin (r+1)) : Nonempty (V j).X := by
  induction j using Fin.induction with
  | zero => infer_instance
  | succ j ih =>
    obtain ⟨x⟩ := ih
    exact ⟨(cuts j).i.val.base x⟩

theorem descend_positive (h : (V (Fin.last r)).L.data.Metric) (hp : h.IsPositive)
    (j : Fin (r+1)) : ∃ m : (V j).L.data.Metric, m.IsPositive := by
  induction j using Fin.reverseInduction with
  | last => exact ⟨h,hp⟩
  | cast j ih =>
    obtain ⟨m,hm⟩ := ih
    exact (cuts j).positive m hm

variable (he : -Line.cl (Tangent.canonical (b (Fin.last r))) = r • Line.cl (V (Fin.last r)).L)
include he

theorem descend_index [Nonempty (V 0).X] (j : Fin (r+1)) :
    -Line.cl (Tangent.canonical (b j)) = j.val • Line.cl (V j).L := by
  induction j using Fin.reverseInduction with
  | last => exact he
  | cast j ih =>
    let := stage_nonempty V cuts j.castSucc
    exact (cuts j).index (k := j.val) ih

theorem genus_of_flag [T2Space (V 0).X] [SecondCountableTopology (V 0).X]
    [CompactSpace (V 0).X] [ConnectedSpace (V 0).X] : CurveIndex.genus (V 0).A = 1 := by
  apply (CurveIndex.genus_one_iff_canonical (b 0)).mpr
  have e := descend_index V b cuts he 0
  exact neg_eq_zero.mp (e.trans (zero_smul ℕ _))

end
end KT3.CI.DP

#print axioms KT3.CI.DP.Cut.positive
#print axioms KT3.CI.DP.stage_nonempty
#print axioms KT3.CI.DP.descend_positive
#print axioms KT3.CI.DP.descend_index
#print axioms KT3.CI.DP.genus_of_flag
