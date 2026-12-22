import DPConnectNonempty
import DPConnectScalar
/-! # Connectedness of smooth ample cuts -/
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical Topology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP
noncomputable section

open AnalyticGeometry AnalyticGeometry.Cartier.Pullback
open KT3.IdealSequence RankDescent OrderedCech OrderedCech.Comparison

/-- A smooth divisor cut out by a positive line bundle is connected, including
the assertion of nonemptiness. The dimension downstairs is at least two. -/
theorem Cut.connected {S T : Stage} {n : ℕ}
    [CompactSpace T.X] [ConnectedSpace T.X]
    (C : Cut S T (n+1)) (g : T.L.data.Metric) (hg : g.IsPositive) :
    ConnectedSpace S.X := by
  let := C.nonempty g hg
  exact connected_of_ideal C.closed (C.ideal_vanish (Nat.add_comm 1 (n+1))
    (Nat.zero_lt_succ _) g hg)
end
end KT3.CI.DP
#print axioms KT3.CI.DP.Cut.connected
