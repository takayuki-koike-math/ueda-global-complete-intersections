import ProductEstimate
import ProductCotangent
import ProductExtensionAgreement

/-! # Proposition 4.1 with local geometric and operator inputs

All twists, sections and positive pole orders are quantified after
the choice of both constants. No Laurent family, transverse discs,
common radius, coefficient bounds or extension of the quotients is supplied. -/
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
  [SecondCountableTopology X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  {J Q : Type} {U : J → Opens Y} {A : Atlas Y} {AX : Atlas X}
  {q : ℕ} {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)} {i : A.object ⟶ AX.object}

variable (hi : ClosedEmbedding.Presentation i)
  (gx : Fundamental.Metric bx) (hx : gx.Kahler)
  (gy : Fundamental.Metric by') (hy : gy.Kahler)

open ANNS ANNS.SmoothBundle ANNS.SmoothBundle.CoordinateCover Bundle
open scoped ContDiff Manifold
attribute [local instance] KahlerOne.finite

open SerreRestriction NormalCover Laurent Leading
open Transverse
set_option synthInstance.maxSize 65536


variable [Fintype J]
variable {n r : ℕ} [ChartedSpace (Fin n → ℝ) X]
    {B : X → Type} [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x, Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ X]
    (C₀ : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P₀ : SquareSmoothPartition (E := Fin n → ℝ) (fun j => (C₀.chart j).source))


open HolBundle.Presentation
variable [MeasurableSpace X] [BorelSpace X]
    (h : (CanonicalDual.dualPresentation (idealLine hi bx by')).Metric)
    (D₀ : FormTopology.Cover (CanonicalDual.dualPresentation (idealLine hi bx by')))
    (T : SobolevFrames C₀ (CanonicalDual.dualPresentation (idealLine hi bx by')) (q+1+1) (q+1))
    (K : T.LocalOperators D₀ gx h (poleParameter hi gx hx gy) le_rfl)
    (hΦ : ∀ j, MeasureTheory.MeasurePreserving (T.realCoord j) MeasureTheory.volume MeasureTheory.volume)

open StepTwo SobolevMatch
include hy P₀ K hΦ in
theorem uniform_all_sections
    (P : ProductCover i U (q+1))
    (hc : ∀ j, Convex ℝ (P.d j '' (U j : Set Y)))
    (hne : ∀ j, (U j : Set Y).Nonempty)
    {V : J → Set Y} (full : ∀ p, ∃ j, p ∈ V j) (E : P.Extension V)
    (cov : iSup U = ⊤) (N : Edges U Torus) (cl : Cech.Closed N) (hn : P.Normalized N)
    (noExt : ∀ m : ℕ, 0 < m → ∀ u, pullUnit i u ≠ m • Cech.classOf cov N cl)
    (L : P.FormRead bx by') :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ P.Bound cov C ρ := by
  let B : P.Compatible V := ⟨E.changes,E.base_eq,E.factor_eq⟩
  let F := B.family cov hn cl full
  obtain ⟨j,hj⟩ := full (Classical.arbitrary Y)
  have hmem := E.inner j (subset_closure hj)
  apply B.bound full cov cl hn
  exact F.uniform_of_product_sections hi gx hx gy hy C₀ P₀ h D₀ T K hΦ P hc hne
    noExt (L.build hi (F := F) hn hmem) (B.sections full cov cl hn)

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.uniform_all_sections
