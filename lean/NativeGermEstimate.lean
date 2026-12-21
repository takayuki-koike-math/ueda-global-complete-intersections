import NativeTwist
import MetricGermEstimate

/-! # The estimate specialized to the ANNS Dolbeault complex with its integral adjoints -/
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
set_option maxHeartbeats 820000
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
  (F : LaurentFamily A U Q)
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
    (e : C₀.compatible ≃ₗ[ℂ] D₀.Global (q+1+1) (q+1))
    (K₀ : TwistedFrames C₀ (NativeDolbeault.flat gx h D₀ q e (poleParameter hi gx hx gy) le_rfl))
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B) (ρ : C₀.PositiveChartDensity)
    (hg : C₀.SmoothHermitian g) (hρ : C₀.SmoothDensity ρ)
    (pair : ∀ u v, C₀.sobolevMetricInner P₀ g ρ u v =
      integralPair gx h (q+1) (D₀.readForm (q+1+1) (q+1) (e u)) (D₀.readForm (q+1+1) (q+1) (e v)))

include hy P₀ K₀ g ρ hg hρ pair in
theorem uniform_of_native_equations
    (adm : ∀ j, Potential.Admissible by' (U j))
    (noExt : ∀ m : ℕ, 0 < m → ∀ u,
      pullUnit i u ≠ m • Cech.classOf F.cover F.normal F.closedN)
    {C : Primitive.Charts J (ComplexTangent.H (q+1+1))}
    (a : F.CotangentCharts i bx by' (KahlerOne.sections i bx by') C)
    (equations : StepTwo.Equations bx by' i F) : F.Uniform := by
  have pair' (u v) : C₀.sobolevMetricInner P₀ g ρ u v = (NativeDolbeault.middle gx h D₀ q e).pair u v :=
    (pair u v).trans (NativeDolbeault.middle_pair gx h D₀ q e u v).symm
  exact F.uniform_of_metric_equations (E := D₀.Global (q+1+1) q)
    (Z := D₀.Global (q+1+1) (q+1+1)) (D := NativeDolbeault.complex gx h D₀ q e)
    hi gx hx gy hy C₀ P₀ (NativeDolbeault.read gx h D₀ q e) h
    (NativeDolbeault.metricRead gx h D₀ q e) K₀ g ρ hg hρ pair'
    (NativeDolbeault.stage_continuous gx h D₀ q) adm noExt a
    (fun Q => PoleChart.pointRead_cover hi Q D₀) equations

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.uniform_of_native_equations
