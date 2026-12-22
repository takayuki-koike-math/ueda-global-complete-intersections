import DPKPRank

/-! # Last term of the restriction sequence for the auxiliary cuts -/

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


variable {S T : Stage} [T2Space S.X] [CompactSpace S.X] {n : ℕ} (b : S.A.Pure n)
    {M : Serre.Coefficients S.A} (hM : Modules.Invertible M)

include b hM in
theorem group_finite (q : ℕ) : FiniteDimensional ℂ (Serre.Group S.A M q) :=
  (Serre.finite_pair b (E := HolBundle.Gluing.ofModule (A := S.A) hM)
    (HolBundle.Gluing.sectionIso (A := S.A) hM) q 0).1

include b hM in
theorem group_excess : Subsingleton (Serre.Group S.A M (n+1)) := by
  let E := HolBundle.Gluing.ofModule (A := S.A) hM
  let e := Serre.ordinary b (E := E) (HolBundle.Gluing.sectionIso (A := S.A) hM) (n+1)
  have : Subsingleton (Dolbeault.Dol E.data 0 (n+1)) :=
    Hodge.dol_excess b (Or.inr (Nat.lt_succ_self n))
  exact e.symm.injective.subsingleton

include b hM in
theorem push_finite {i : S.A.object ⟶ T.A.object} (hi : ClosedEmbedding.Presentation i) (q : ℕ) :
    FiniteDimensional ℂ (Serre.Group T.A (ImageComparison.direct i M) q) := by
  let := group_finite b hM q
  exact Module.Finite.equiv (ImageComparison.equivalence hi M q).symm

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.group_finite
#print axioms KT3.CI.DP.Hilbert.group_excess
#print axioms KT3.CI.DP.Hilbert.push_finite
