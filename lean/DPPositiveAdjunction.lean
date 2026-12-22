import DPFlagStep
import GlobalResidue
import CanonicalUntwist

/-! # §5. Adjunction down the unblown flag

The residue isomorphism for an arbitrary smooth hypersurface identifies
the restriction of its simple-pole line with the canonical bundle of the
hypersurface. The Picard identity for the polarization then descends.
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

open AnalyticGeometry AnalyticGeometry.Cartier.Pullback
open KT3.IdealSequence RankDescent

namespace Cut

variable {S T : Stage} {d : ℕ} (C : Cut S T d)

abbrev adjoint :=
  (Modules.tensor (InternalHom.dual (sheaf C.i))).obj (Tangent.canonical C.large).sheaf

/-- Adjunction with the canonical bundles in the ANNS presentation. -/
def adjunctionIso [Nonempty S.X] :
    FlatIdeal.pull C.i C.adjoint ≅ (Tangent.canonical C.small).sheaf := by
  let := C.t2
  let := C.countable
  let e : C.adjoint ≅ pole C.i C.large :=
    (Modules.tensor (InternalHom.dual (sheaf C.i))).mapIso (Tangent.canonicalIso C.large)
  exact (Modules.inverse (ringed C.i)).mapIso e ≪≫
    ResidueStalks.Global.adjunction C.closed C.large C.small ≪≫
    ResidueStalks.canonicalIso C.small ≪≫ (Tangent.canonicalIso C.small).symm

theorem adjunction [Nonempty S.X] :
    Line.cl (Tangent.canonical C.small) =
      Intersection.restrictLine C.i (Line.cl (Tangent.canonical C.large) + Line.cl T.L) := by
  let := C.t2
  let := C.countable
  have hI := rank_one C.closed C.large C.small
  have hL : Line.cl T.L = -lineClass (sheaf C.i) hI :=
    ideal_class C.closed C.small T.L.rank C.simple C.zeros
  have hM : Modules.Invertible C.adjoint :=
    Framing.invertible_tensor (Tangent.canonical C.large).rank (dual_rank hI)
  have he : lineClass C.adjoint hM = Line.cl (Tangent.canonical C.large) + Line.cl T.L := by
    refine (Framing.remark_3_104_tensor (Tangent.canonical C.large).rank (dual_rank hI)).trans ?_
    exact congrArg (lineClass (Tangent.canonical C.large).sheaf
      (Tangent.canonical C.large).rank + ·) ((dual_class hI).trans hL.symm)
  refine ((class_eq_iff (Tangent.canonical C.small).rank
    (FramePullback.invertible (ringed C.i) hM)).mpr ⟨C.adjunctionIso.symm⟩).trans ?_
  exact (Intersection.restrict_apply C.i hM).symm.trans
    (congrArg (Intersection.restrictLine C.i) he)

/-- Cutting by a section of the polarization decreases the index by one. -/
theorem index [Nonempty S.X] {k : ℕ}
    (h : -Line.cl (Tangent.canonical C.large) = (k+1) • Line.cl T.L) :
    -Line.cl (Tangent.canonical C.small) = k • Line.cl S.L := by
  have e : -(Line.cl (Tangent.canonical C.large) + Line.cl T.L) = k • Line.cl T.L := by
    rw [neg_add,h,succ_nsmul,add_assoc,add_neg_cancel,add_zero]
  have f := congrArg (Intersection.restrictLine C.i) e
  rw [map_neg,map_nsmul,C.line] at f
  exact (congrArg Neg.neg C.adjunction).trans f

end Cut
end
end KT3.CI.DP

#print axioms KT3.CI.DP.Cut.adjunctionIso
#print axioms KT3.CI.DP.Cut.adjunction
#print axioms KT3.CI.DP.Cut.index
