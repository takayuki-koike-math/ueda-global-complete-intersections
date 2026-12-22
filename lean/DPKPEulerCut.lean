import DPKPTotal
import DPKPExcess

/-! # Euler characteristic of a line restricted to an auxiliary cut -/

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


open Sequence
variable {S T : Stage} [T2Space S.X] [T2Space T.X]
    [CompactSpace S.X] [CompactSpace T.X] {n : ℕ}

theorem restriction_total {i : S.A.object ⟶ T.A.object} (hi : ClosedEmbedding.Presentation i)
    (b : T.A.Pure (n+1)) (a : S.A.Pure n)
    {A B : Serre.Coefficients T.A} {D : Serre.Coefficients S.A}
    (hA : Modules.Invertible A) (hB : Modules.Invertible B) (hD : Modules.Invertible D)
    {f : A ⟶ B} {g : B ⟶ ImageComparison.direct i D} {w : f ≫ g = 0}
    (ex : (ShortComplex.mk f g w).ShortExact) :
    euler T.A (n+1) (lineClass B hB) - euler T.A (n+1) (lineClass A hA) =
      euler S.A n (lineClass D hD) := by
  have hz : Scalar.dim T.A.object.scalar
      (co (R := T.A.object) (ImageComparison.direct i D) (n+1)) = 0 := by
    let := group_excess a hD
    have : Subsingleton (Serre.Group T.A (ImageComparison.direct i D) (n+1)) :=
      (ImageComparison.equivalence hi D (n+1)).injective.subsingleton
    exact Module.finrank_zero_of_subsingleton (R := ℂ)
      (M := Serre.Group T.A (ImageComparison.direct i D) (n+1))
  refine (total_eq (R := T.A.object) (S := ShortComplex.mk f g w) ex
    (fun q => group_finite b hA q) (fun q => group_finite b hB q)
    (fun q => push_finite a hD hi q) n hz).trans ?_
  apply Finset.sum_congr rfl
  intro q _
  exact congrArg (fun k : ℕ => (-1 : ℤ)^q * k) (ImageComparison.equivalence hi D q).finrank_eq

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.restriction_total
