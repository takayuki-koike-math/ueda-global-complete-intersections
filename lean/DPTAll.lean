import DPTInduction
import DPTUnit

/-! # §2.2. The fundamental equations and the base point in every dimension -/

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

namespace KT3.CI.DP.Hilbert
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open Tangent AnalyticGeometry KodairaEmbedding

open CategoryTheory.Limits CurveIndex OrderedCech OrderedCech.Comparison
attribute [local instance] ANNS.ChapterII.sections_additive

open Filter Set ComplexTangent Down.Bertini
open scoped Topology


open KT3.CI.DP.Hilbert.Graded
variable {T : Stage} [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X]
    [ConnectedSpace T.X] {r : ℕ}

variable (b : T.A.Pure (r+2)) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = (r+1) • Line.cl T.L)
    (hd : Degree.top (S := T) b = 1)

include hm hp he hd

/-- In the section ring, multiplication by the next basis section
modulo its predecessors is injective in every degree. -/
theorem all_cuts (s : Fin (r+2) → sec T.L.sheaf ⊤) (hc : Complete s)
    (j : Fin (r+2)) :
    ∀ k, ∀ u : Rk T k, times (s j) k u ∈ part s j.val (k+1) → u ∈ part s j.val k :=
  Third.all_cuts_of_unit b hm hp he hd s hc
    (fun h hp' hn hδ ha => Third.unit_regular h hp' hn (const_mem T 1) hδ ha) j

theorem later_cuts (s : Fin (r+2) → sec T.L.sheaf ⊤) (hc : Complete s) : LaterCuts s :=
  fun j _ => Eventually.of_forall (all_cuts b hm hp he hd s hc j)

/-- The base-point assertion used in §2.2 (smooth degree-one case of
KP, Proposition 2.2(ii)). -/
theorem point_of_numbers : PointCondition b := by
  obtain ⟨s,hc⟩ := system_of_numbers b hm hp he hd
  exact point_of_cancellation b hm hp he hd s hc
    (fun j _ => Eventually.of_forall (all_cuts b hm hp he hd s hc j))

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.all_cuts
#print axioms KT3.CI.DP.Hilbert.later_cuts
#print axioms KT3.CI.DP.Hilbert.point_of_numbers
