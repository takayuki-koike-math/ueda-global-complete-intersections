import Proposition41Bundles
import FirstOrderCoordinates
import ProductPoleOverlap

/-! # Proposition 4.1 on the fixed neighborhoods of the local setup

The normal line in the exclusion is the holomorphic tangent quotient.
The retraction acts only on locally constant coefficients. Neither a flat
extension nor a collection of local frames needs to be postulated. -/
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

open SerreRestriction NormalCover Laurent Leading
open Transverse
open AnalyticGeometry.Potentials.FlatLines HolBundle ANNS.ChapterIII.ComplexTangent
open StepTwo
set_option synthInstance.maxSize 65536


variable [Fintype J]

include hx in
theorem proposition_4_1_geometric
    (P : ProductCover i U (q+1))
    (hc : ∀ j, Convex ℝ (P.d j '' (U j : Set Y)))
    (hne : ∀ j, (U j : Set Y).Nonempty)
    {V : J → Set Y} (full : ∀ p, ∃ j, p ∈ V j) (E : P.Extension V)
    (cov : iSup U = ⊤) (hp : P.FirstOrder)
    (noExt : Nonextension hi bx by')
    {R : ℝ} (hR : 0 < R) (hP : P.HasProducts R) (r : X → Y)
    (hr : ContinuousOn r (↑(iSup P.W) : Set X)) (hid : ∀ p, r (i.val.base p) = p)
    {ρ₀ : ℝ} (h₀ : 0 < ρ₀) :
    HasFlatStructure (normalLine hi bx by') ∧ P.Supplies cov ∧
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ ρ₀ ∧ ρ < R ∧
      ∀ (L : HolBundle.Object A 1), HasFlatStructure L →
      ∀ (hn : ¬ Isomorphic L (Line.trivial A)) (D : P.UnitLift cov L)
        (ν : ℕ) (hν : 0 < ν) (s : D.Sections ν) (h : D.Matches ν s),
        let F := D.framed hn ν hν s h
        Supremum.Estimate C F.datum.constantNorm (F.datum.principalNorm ρ) := by
  have hu := P.unit_of_firstOrder hp
  obtain ⟨hs,C,ρ,hC,hρ,hle,est⟩ :=
    proposition_4_1_retract by' hi gx hx P hc hne full E cov hu noExt hP r hr hid
      (lt_min h₀ (half_pos hR))
  exact ⟨normal_flat by' hi P (P.parallel_of_unit hu) cov,hs,C,ρ,hC,hρ,
    hle.trans (min_le_left _ _),
    lt_of_le_of_lt (hle.trans (min_le_right _ _)) (half_lt_self hR),est⟩

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.proposition_4_1_geometric
