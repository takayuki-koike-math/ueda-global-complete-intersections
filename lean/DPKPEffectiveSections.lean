import DPKPDomain
import DPKPRestriction
import DPFlagLift
import ANNS.ChapterIII.FlatLineTrivial
import ANNS.ChapterIII.CurveSmallDegree

/-! # §2.2. Global sections of an effective class and a zero of a nontrivial class -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent HolBundle
open Descent Descent.Frame AnalyticGeometry CurveIndex
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext CurveIndex.carrierCompact
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open KodairaEmbedding HolBundle.Presentation

variable {T : Stage}

theorem effective_rep (D : Picard.Classes T.A.object) :
    ∃ L : HolBundle.Object T.A 1, D = Line.cl L := by
  refine Quotient.inductionOn D ?_
  rintro ⟨M,hM⟩
  exact ⟨Gluing.ofModule (A := T.A) hM,(class_eq_iff hM _).mpr
    ⟨Gluing.sectionIso (A := T.A) hM⟩⟩

theorem effective_section (L : HolBundle.Object T.A 1)
    (hd : 0 < hZero T.A.object (Line.cl L)) :
    ∃ s : sec L.sheaf ⊤, s ≠ 0 := by
  rw [sections_dimension] at hd
  have : Nontrivial (Global L) := Module.nontrivial_of_finrank_pos hd
  obtain ⟨s,hs⟩ := exists_ne (0 : Global L)
  obtain ⟨t,rfl⟩ := (L.data.fromSheaf ⊤).surjective s
  exact ⟨t,fun hz => hs (hz.symm ▸ map_zero _)⟩

theorem effective_point (L : HolBundle.Object T.A 1) (s : sec L.sheaf ⊤)
    (hL : Line.cl L ≠ 0) : ∃ p : T.X, DP.ev L s p = 0 := by
  by_contra! h
  obtain ⟨a⟩ := (Framing.frames_iff (M := L.sheaf)).mpr L.rank
  apply hL
  have he := FlatLine.trivialize (X := T.A.object) a (s := s) (by
    intro i p
    have hr := (DP.ev_ne s (a.frame i) p.property).mp (h p.val)
    rw [components_val _ (a.frame i) le_rfl p 0] at hr
    exact hr)
  exact ((class_eq_iff (unit_invertible _) L.rank).mpr he).symm.trans (unit_class _)

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.effective_rep
#print axioms KT3.CI.DP.Hilbert.effective_section
#print axioms KT3.CI.DP.Hilbert.effective_point
