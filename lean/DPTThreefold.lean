import DPTFlagChain
import DPTFinal

/-! # §2.2. The third fundamental equation on a smooth del Pezzo threefold -/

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
    [ConnectedSpace T.X]

variable (b : T.A.Pure 3) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = 2 • Line.cl T.L)
    (hd : Degree.top (S := T) b = 1)

include hm hp he hd

/-- Cancellation modulo the first two equations, including degree zero. -/
theorem third_threefold (s : Fin 3 → sec T.L.sheaf ⊤) (hc : Complete s) :
    ∀ k, ∀ u : Rk T k, times (s 2) k u ∈ part s 2 (k+1) → u ∈ part s 2 k := by
  obtain ⟨g,hg⟩ := positive_of_veryAmple_power T.L hm hp
  exact Third.third_of_chain b hm hp he hd s hc (Third.high_chain (r := 1) b g hg he)

/-- The base point and simplicity assertion of KP, Proposition 2.2(ii),
in dimension three, with no hypothesis on the base scheme. -/
theorem point_threefold : PointCondition b := by
  obtain ⟨s,hc⟩ := system_of_numbers (T := T) (r := 1) b hm hp he hd
  apply point_of_later (T := T) (r := 1) b hm hp he hd s hc
  intro j hj
  have e : j = 2 := Fin.ext (by change j.val = 2; omega)
  subst j
  exact Eventually.of_forall (third_threefold b hm hp he hd s hc)

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.third_threefold
#print axioms KT3.CI.DP.Hilbert.point_threefold
