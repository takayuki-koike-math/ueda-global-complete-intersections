import DPFlagKodaira
import DPPositiveAdjunction
import DPEllipticSerre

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
set_option maxHeartbeats 330000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP
noncomputable section

open AnalyticGeometry AnalyticGeometry.Cartier.Pullback
open KT3.IdealSequence RankDescent OrderedCech OrderedCech.Comparison

open HolBundle.Presentation.Hodge

variable {S T : Stage} {n : ℕ} (C : Cut S T (n+1))

def twist_iso {X : Type} [TopologicalSpace X] {A : Atlas X} {d : ℕ}
    (b : A.Pure d) (L : HolBundle.Object A 1) (M : Serre.Coefficients A)
    (e : InternalHom.dual M ≅ L.sheaf) :
    Serre.twist b M ≅ (canonicalTwist b L).sheaf :=
  (RankDescent.tensorSecond (Tangent.omega b d)).mapIso e ≪≫ Tangent.omegaTensor b d L

def Cut.idealTwist :
    Serre.twist C.large (sheaf C.i) ≅ (canonicalTwist C.large T.L).sheaf := by
  let := C.t2
  let := C.countable
  have hI := rank_one C.closed C.large C.small
  have hL : Line.cl T.L = -lineClass (sheaf C.i) hI :=
    ideal_class C.closed C.small T.L.rank C.simple C.zeros
  let e := Classical.choice ((class_eq_iff (dual_rank hI) T.L.rank).mp
    ((dual_class hI).trans hL.symm))
  exact twist_iso C.large T.L (sheaf C.i) e

theorem Cut.ideal_vanish [CompactSpace T.X] {q l : ℕ} (hql : q+l = n+2) (hl : 0 < l) (g : T.L.data.Metric) (hg : g.IsPositive) :
    Subsingleton (Serre.Group T.A (sheaf C.i) q) := by
  let := C.t2
  let := C.countable
  have hI := rank_one C.closed C.large C.small
  have hz := ModuleCat.isZero_iff_subsingleton.mp
    (theorem_2_119_pure C.large T.L g hg l hl)
  have h0 : Subsingleton (Serre.Group T.A (Serre.twist C.large (sheaf C.i)) l) := by
    constructor
    intro u v
    apply (Serre.Group.change (A := T.A) l C.idealTwist).injective
    exact hz.elim _ _
  apply subsingleton_of_forall_eq 0
  intro u
  apply (Serre.induced (E := Gluing.ofModule (A := T.A) hI)
    (Gluing.sectionIso (A := T.A) hI) (Tangent.Hermitian.choose C.large)
    hql).injective
  rw [map_zero]
  ext x
  rw [h0.elim x 0,map_zero]
  rfl

end
end KT3.CI.DP
#print axioms KT3.CI.DP.twist_iso
#print axioms KT3.CI.DP.Cut.idealTwist
#print axioms KT3.CI.DP.Cut.ideal_vanish
