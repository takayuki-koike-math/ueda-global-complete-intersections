import AdaptedEstimate
import InducedMetric
import ProductSupremum
import ResiduePatch

/-! # Proposition 4.1 in supremum norms, with a prescribed upper radius -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000

open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual HolBundle
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
open AnalyticGeometry.Picard.Torus (realEquiv)

namespace KT3.LaurentFamily
noncomputable section

open KahlerOne
variable {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  [ConnectedSpace Y]
  {J Q : Type} {U : J → Opens Y} {A : Atlas Y} {AX : Atlas X}
  {q : ℕ} {bx : AX.Pure (q+1+1)} (by' : A.Pure (q+1)) {i : A.object ⟶ AX.object}

variable (hi : ClosedEmbedding.Presentation i)
  (gx : Fundamental.Metric bx) (hx : gx.Kahler)


open ANNS ANNS.SmoothBundle ANNS.SmoothBundle.CoordinateCover Bundle
open scoped ContDiff Manifold
attribute [local instance] KahlerOne.finite

open SerreRestriction NormalCover Laurent Leading
open Transverse
set_option synthInstance.maxSize 65536


variable [Fintype J]

open StepTwo SobolevMatch HolBundle.Presentation


open ANNS.ChapterIII.ComplexTangent
open scoped ENNReal

include hi hx by' in
theorem uniform_supremum
    (P : ProductCover i U (q+1))
    (hc : ∀ j, Convex ℝ (P.d j '' (U j : Set Y)))
    (hne : ∀ j, (U j : Set Y).Nonempty)
    {V : J → Set Y} (full : ∀ p, ∃ j, p ∈ V j) (E : P.Extension V)
    (cov : iSup U = ⊤) (N : Edges U Torus) (cl : Cech.Closed N) (hn : P.Normalized N)
    (noExt : ∀ m : ℕ, 0 < m → ∀ u, pullUnit i u ≠ m • Cech.classOf cov N cl)
    {ρ₀ : ℝ} (h₀ : 0 < ρ₀) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ ρ₀ ∧ ∀ D : P.Datum cov,
      D.constantNorm ≤ ENNReal.ofReal C * D.principalNorm ρ := by
  have hemb : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := hemb.toIsEmbedding.t2Space
  let : CompactSpace Y := hemb.compactSpace
  let := bx.charted
  let := by'.charted
  let := ChartedSpace.secondCountable_of_sigmaCompact (H (q+1+1)) X
  let := ChartedSpace.secondCountable_of_sigmaCompact (H (q+1)) Y
  let g := InducedMetric.induced by' (ResidueStalks.immersion hi) gx
  have hg := InducedMetric.induced_kahler by' (ResidueStalks.immersion hi) gx hx
  obtain ⟨C,r,hC,hr,he⟩ := uniform_adapted hi gx hx g hg P hc hne full E cov N cl hn noExt
  refine ⟨C,min r ρ₀,hC,lt_min hr h₀,min_le_right _ _,?_⟩
  exact (ProductCover.bound_iff_norm hC).mp (he.lower_radius (lt_min hr h₀) (min_le_left _ _))

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.uniform_supremum
