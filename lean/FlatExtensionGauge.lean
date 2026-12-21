import FlatExtension
import ANNS.ChapterIII.UedaConnectedGauge

/-! # Lifting the prescribed unitary transitions, including the choice of frames -/
open CategoryTheory TopologicalSpace Filter
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open OrderedCech.Comparison OrderedCech.TopologicalComparison OrderedCech.Comparison.BaseMap
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open scoped Topology Classical

namespace KT3.FlatExtension
noncomputable section
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}} {J G : Type} [AddCommGroup G]
    {U : J → Opens Y} {W : J → Opens X} (f : Y ⟶ X)
    (h : ∀ j p, f p ∈ W j ↔ p ∈ U j) (cov : iSup U = ⊤)

theorem restrict_adjust (a : Edges W Torus) (u : J → Torus) :
    FlatTrace.restrict f h (adjust a u) = adjust (FlatTrace.restrict f h a) u := by
  funext t
  apply Subtype.ext
  funext x
  rw [← Transition.value_eq,← Transition.value_eq (adjust (FlatTrace.restrict f h a) u)]
  have hj : x.val ∈ U (t 0) := x.property 0
  have hk : x.val ∈ U (t 1) := x.property 1
  rw [FlatTrace.eval f h _ _ _ _ hj hk,adjust_value _ _ _ _ hj hk,
    adjust_value _ _ _ _ ((h _ _).mpr hj) ((h _ _).mpr hk),FlatTrace.eval f h _ _ _ _ hj hk]

include cov in
theorem prescribed (r : X → Y) (hr : ContinuousOn r (↑(iSup W) : Set X))
    (hid : ∀ y, r (f y) = y) (hW : ∀ j, ContractibleSpace ↥(W j))
    (hc : ∀ j, IsConnected (U j : Set Y)) (a : Edges U Torus) (ha : Cech.Closed a) :
    ∃ b : Edges W Torus, Cech.Closed b ∧ FlatTrace.restrict f h b = a := by
  obtain ⟨b,hb,he⟩ := exists_edges f h cov r hr hid hW (Cech.classOf cov a ha)
  obtain ⟨u,hu⟩ := adjust_of_equal cov hc (FlatTrace.closed f h b hb) ha he
  exact ⟨adjust b u,adjust_closed hb u,(restrict_adjust f h b u).trans hu⟩

end
end KT3.FlatExtension
#print axioms KT3.FlatExtension.restrict_adjust
#print axioms KT3.FlatExtension.prescribed
