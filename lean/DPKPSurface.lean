import DPKPSecond
import DPKPFactor

/-! # KP Proposition 2.2(ii) on smooth surfaces and the remaining higher cuts -/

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

variable {T : Stage} [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X]
    [ConnectedSpace T.X]

/-- Only the third equation and subsequent equations occur in this
condition. Membership is in the ideal of the preceding equations. -/
def LaterCuts {r : ℕ} (s : Fin (r+2) → sec T.L.sheaf ⊤) : Prop :=
  ∀ j : Fin (r+2), 2 ≤ j.val → ∀ᶠ k in atTop, ∀ u : Global (Line.power T.L k),
    times (s j) k u ∈ part s j.val (k+1) → u ∈ part s j.val k

variable {r : ℕ}
variable (b : T.A.Pure (r+2)) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = (r+1) • Line.cl T.L)
    (hd : DP.Degree.top (S := T) b = 1)

include hm hp hd in
theorem first_two (s : Fin (r+2) → sec T.L.sheaf ⊤) (hc : Complete s) (h : LaterCuts s) :
    Cancellation s := by
  obtain ⟨g,hg⟩ := positive_of_veryAmple_power T.L hm hp
  intro j hj
  by_cases h₂ : 2 ≤ j.val
  · exact h j h₂
  have e : j = 1 := Fin.ext (by change j.val = 1; omega)
  subst j
  exact second_cancel s hc (fundamental_unsplit b g hg hd)

include hm hp he hd in
theorem point_of_later (s : Fin (r+2) → sec T.L.sheaf ⊤) (hc : Complete s)
    (h : LaterCuts s) : PointCondition b :=
  point_of_cancellation b hm hp he hd s hc (first_two b hm hp hd s hc h)

/-- Degree-one del Pezzo surface. There are exactly two sections in a
basis. Neither the base point nor a smooth member is supplied. -/
theorem point_surface (B : T.A.Pure 2) {l : ℕ} (hl : 0 < l)
    (hv : VeryAmple (Line.power T.L l))
    (hk : -Line.cl (Tangent.canonical B) = Line.cl T.L)
    (ht : Degree.top (S := T) B = 1) : PointCondition B := by
  have e : -Line.cl (Tangent.canonical B) = (0+1 : ℕ) • Line.cl T.L := by simpa using hk
  obtain ⟨s,hc⟩ := system_of_numbers (T := T) (r := 0) B hl hv e ht
  apply point_of_cancellation (T := T) (r := 0) B hl hv e ht s hc
  obtain ⟨g,hg⟩ := positive_of_veryAmple_power T.L hl hv
  intro j hj
  have ej : j = 1 := Fin.ext (by change j.val = 1; omega)
  subst j
  exact second_cancel s hc (unsplit B g hg ht)

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.first_two
#print axioms KT3.CI.DP.Hilbert.point_of_later
#print axioms KT3.CI.DP.Hilbert.point_surface
