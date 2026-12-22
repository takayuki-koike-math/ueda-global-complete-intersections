import CLPTExact
import NativeGermEstimate

/-! # Exactness on native smooth forms with their integral pairing -/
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
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 220000

open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual HolBundle
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
open AnalyticGeometry.Picard.Torus (realEquiv)

namespace KT3.CI.CLPT
noncomputable section

open KahlerOne
variable {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [SecondCountableTopology X]
   {A : Atlas Y} {AX : Atlas X}
  {q : ℕ} {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)} {i : A.object ⟶ AX.object}

variable (hi : ClosedEmbedding.Presentation i)
  (gx : Fundamental.Metric bx)

open ANNS ANNS.SmoothBundle ANNS.SmoothBundle.CoordinateCover Bundle
open scoped ContDiff Manifold
attribute [local instance] KahlerOne.finite

open SerreRestriction NormalCover Laurent Leading
open KT3.LaurentFamily
set_option synthInstance.maxSize 65536


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {V : Submodule ℂ H} (α : AntiParameter (idealLine hi bx by') V)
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
    (K₀ : TwistedFrames C₀ (NativeDolbeault.flat gx h D₀ q e α le_rfl))
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B) (ρ : C₀.PositiveChartDensity)
    (hg : C₀.SmoothHermitian g) (hρ : C₀.SmoothDensity ρ)
    (pair : ∀ u v, C₀.sobolevMetricInner P₀ g ρ u v =
      integralPair gx h (q+1) (D₀.readForm (q+1+1) (q+1) (e u)) (D₀.readForm (q+1+1) (q+1) (e v)))

include P₀ K₀ g ρ hg hρ pair in
theorem native_exact (hz : Subsingleton (Serre.Group AX (IdealSequence.sheaf i) 1)) :
    ∀ᶠ a in 𝓝 0, α.ExactAt q a := by
  have pair' (u v) : C₀.sobolevMetricInner P₀ g ρ u v = (NativeDolbeault.middle gx h D₀ q e).pair u v :=
    (pair u v).trans (NativeDolbeault.middle_pair gx h D₀ q e u v).symm
  let R := NativeDolbeault.read gx h D₀ q e
  let S := NativeDolbeault.metricRead gx h D₀ q e
  exact α.exact_near (D := NativeDolbeault.complex gx h D₀ q e) C₀ P₀ (idealLineIso hi bx by') bx R g ρ hg hρ pair'
    (NativeDolbeault.stage_continuous gx h D₀ q)
    (α.adjoint_prev gx h q R S (Nat.le_succ _))
    (α.adjoint_mid gx h q R S le_rfl) K₀ gx hz

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.native_exact
