import DPLower

/-! # §2.2. Lifting the remaining defining sections through one divisor sequence -/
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

open AnalyticGeometry KT3.IdealSequence

variable {S T : Stage} {d r : ℕ} (C : Cut S T d)

theorem restricted_line : Nonempty (S.L.sheaf ≅ FlatIdeal.pull C.i T.L.sheaf) := by
  apply (class_eq_iff S.L.rank (FramePullback.invertible (ringed C.i) T.L.rank)).mp
  exact C.line.symm.trans (Intersection.restrict_apply C.i T.L.rank)

theorem lift_section (h : Subsingleton (Serre.Group T.A (Line.trivial T.A).sheaf 1))
    (s : sec (FlatIdeal.pull C.i T.L.sheaf) ⊤) :
    ∃ u : sec T.L.sheaf ⊤, PullbackStalk.pullSection (ringed C.i) T.L.sheaf ⊤ u = s := by
  let := C.t2
  let := C.countable
  have hI := rank_one C.closed C.large C.small
  have he : Line.cl T.L = -lineClass (sheaf C.i) hI :=
    ideal_class C.closed C.small T.L.rank C.simple C.zeros
  have hK := Framing.invertible_tensor T.L.rank hI
  have hz : Line.cl (Line.trivial T.A) = lineClass (CLPT.K T.L.sheaf (sheaf C.i)) hK := by
    refine Eq.trans ?_ (Framing.remark_3_104_tensor T.L.rank hI).symm
    change Line.cl (Line.trivial T.A) =
      Line.cl T.L + (show Pic (InternalHom.space T.A.functions) from lineClass (sheaf C.i) hI)
    rw [Line.zero,he,neg_add_cancel]
  obtain ⟨e⟩ := (class_eq_iff (Line.trivial T.A).rank hK).mp hz
  let a := Iso.refl (Divisor.image C.i T.L.sheaf)
  have ex := Divisor.short C.closed hI T.L.rank e a
  have hs := Splitting.epi_of_H1_zero ex (ModuleCat.isZero_iff_subsingleton.mpr h)
  exact hs s

theorem lift_tuple (h : Subsingleton (Serre.Group T.A (Line.trivial T.A).sheaf 1))
    (t : Fin r → sec S.L.sheaf ⊤) :
    ∃ s : Fin (r+1) → sec T.L.sheaf ⊤, Nonempty (Restricts C s t) := by
  obtain ⟨e⟩ := restricted_line C
  choose u hu using fun k => lift_section C h (e.hom.val.app (op ⊤) (t k))
  refine ⟨Fin.cons C.definingSection u,⟨⟨rfl,e,?_⟩⟩⟩
  intro k
  rw [Fin.cons_succ]
  exact (hu k).symm

end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.restricted_line
#print axioms KT3.CI.DP.Down.lift_section
#print axioms KT3.CI.DP.Down.lift_tuple
