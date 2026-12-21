import CorrectionOverlap
import FixedLaurent
import FixedLaurentBundle
import NormalNegativeLift

/-! # Proposition 4.1 on all negative powers, with the same circle and constant -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
open KT3.IdealSequence
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
open ANNS.ChapterIII.ComplexTangent KT3.Laurent KT3.Leading
open ANNS.ChapterIII.FiberExpansion
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n)
    {N : Edges U Torus} (hn : P.Normalized N)
    {j k : J} {p : Y} (hj : p ∈ U j) (hk : p ∈ U k)

open KT3.LaurentFamily

theorem power_bound {cov : iSup U = ⊤} {C ρ : ℝ} (hn : P.Normalized N) (cl : Cech.Closed N)
    (hne : ∀ m, 0 < m → Cech.classOf cov (negative N m) (negative_closed cl m) ≠ 0)
    (h : P.Bound cov C ρ) : PowerBound (P.tests hn) C ρ := by
  intro m hm a c hc M hM hp s
  have hb := P.fixed_bound h (negative N m) (negative_closed cl m) (hne m hm) hm
    (finiteData a c) (P.finite_hol a c hn hc) (P.finite_overlap a c hn hc)
    hM (finite_circle a c hp)
  rcases s with ⟨j,p,hj⟩
  exact (congrArg norm (finite_zero a c hj).symm).trans_le (hb j p hj)

/-- Use the line bundle itself, with its ambient lift and prescribed transition germs.
Neither the lift, its nontriviality, nor the sections at the successive stages
are additional hypotheses. -/
theorem power_bundle [CompactSpace X] [T2Space X] {q : ℕ} {bx : AX.Pure (q+1+1)}
    (P : ProductCover i U (q+1)) (by' : A.Pure (q+1)) (hi : ClosedEmbedding.Presentation i)
    (cov : iSup U = ⊤) (M : Edges P.W Torus) (cl : Cech.Closed M)
    (hn : P.Normalized (FlatTrace.restrict i.val.base P.trace M))
    (noExt : Nonextension hi bx by') {C ρ : ℝ} (hC : 0 < C)
    (h : P.BundleBound cov C ρ) : PowerBound (P.tests hn) C ρ := by
  intro m hm a c hc B hB hp s
  let N := FlatTrace.restrict i.val.base P.trace M
  have hcl : Cech.Closed N := FlatTrace.closed i.val.base P.trace M cl
  obtain ⟨D,ht⟩ := P.negative_lift (bx := bx) by' hi cov M cl hn m
  have hL := P.negative_unitary (bx := bx) by' hi cov N hcl hn m
  have hne := P.negative_nontrivial by' hi cov N hcl hn noExt hm
  have hb := D.fixed_bound h hC hL hne (negative N m) ht hm (finiteData a c)
    (P.finite_hol a c hn hc) (P.finite_overlap a c hn hc) hB (finite_circle a c hp)
  rcases s with ⟨j,p,hj⟩
  exact (congrArg norm (finite_zero a c hj).symm).trans_le (hb j p hj)

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.power_bound
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.power_bundle
