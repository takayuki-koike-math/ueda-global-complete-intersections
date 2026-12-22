import DPKPNumbers
import DPKPFlag
import DPBertiniReselect

/-! # §2.2. The base locus is nonempty, and transversality on a given curve suffices -/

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

namespace KT3.CI.DP.Down.Bertini
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open Tangent AnalyticGeometry KodairaEmbedding

open CategoryTheory.Limits CurveIndex OrderedCech OrderedCech.Comparison
attribute [local instance] ANNS.ChapterII.sections_additive

open ComplexTangent Filter Set
open scoped Topology

variable {T : Stage} [T2Space T.X] [CompactSpace T.X]
    [SecondCountableTopology T.X] [ConnectedSpace T.X] {r : ℕ}
variable (b : T.A.Pure (r+2)) {m : ℕ} (hm : 0 < m)
    (hp : VeryAmple (Line.power T.L m))
    (he : -Line.cl (Tangent.canonical b) = (r+1) • Line.cl T.L)
    (hd : DP.Degree.top (S := T) b = 1)

include hm hp he hd

theorem point_of_simple (h : ∀ p, Base T p → Simple b p) : PointCondition b := by
  obtain ⟨s,hc⟩ := Hilbert.system_of_numbers b hm hp he hd
  obtain ⟨A,hA⟩ := (general_members b s (hc.transverse b h)).2.nonempty
  exact point_of_fullRank b hm hp he hd _ (full_rank b s hA)

/-- If all points were off the base locus, Bertini would provide a
smooth flag. The elliptic last intersection supplies a base point. -/
theorem exists_base : ∃ p, Base T p := by
  by_contra hn
  obtain ⟨p,hp,_⟩ := point_of_simple b hm hp he hd (fun x hx => False.elim (hn ⟨x,hx⟩))
  exact hn ⟨p,(hp p).mpr rfl⟩

/-- With the curve of Corollary 1.3 already given, the KP conclusion
itself follows. No hypotheses on the intermediate partial intersections. -/
theorem point_of_curve (s : Fin (r+1) → sec T.L.sheaf ⊤) (ht : TransverseBase b s) :
    PointCondition b := by
  obtain ⟨g,hg⟩ := positive_of_veryAmple_power T.L hm hp
  obtain ⟨t,hf,_⟩ := reselect b s ht g hg
  exact point_of_fullRank b hm hp he hd t hf

end
end KT3.CI.DP.Down.Bertini
#print axioms KT3.CI.DP.Down.Bertini.point_of_simple
#print axioms KT3.CI.DP.Down.Bertini.exists_base
#print axioms KT3.CI.DP.Down.Bertini.point_of_curve
