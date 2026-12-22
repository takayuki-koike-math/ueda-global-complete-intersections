import TwistedGreenDependence
import NativeGermEstimate
import ProductSections
import SobolevFormsOperators
import SobolevMatchMetric

/-! # §4.2. The Green inverse for forms valued in the divisor line -/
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
variable {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [CompactSpace Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {A : Atlas Y} {AX : Atlas X}
  {q : ℕ} {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)} {i : A.object ⟶ AX.object}

variable (hi : ClosedEmbedding.Presentation i)
  (gx : Fundamental.Metric bx) (hx : gx.Kahler)
  (gy : Fundamental.Metric by')

open ANNS ANNS.SmoothBundle ANNS.SmoothBundle.CoordinateCover Bundle
open scoped ContDiff Manifold
attribute [local instance] KahlerOne.finite

open SerreRestriction NormalCover Laurent Leading
open Transverse
set_option synthInstance.maxSize 65536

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

include hΦ in
/-- The only cohomological input is the vanishing in Lemma 4.3.
The Sobolev metric identity comes from integration in the actual frames. -/
theorem green_product (hw : Subsingleton (Serre.Group AX (pole i bx) (q+1))) :
    K.frames.SmoothGreen C₀ P₀ := by
  let e := T.equiv D₀
  let D := NativeDolbeault.complex gx h D₀ q e
  let J := NativeDolbeault.flat gx h D₀ q e (poleParameter hi gx hx gy) le_rfl
  let f := NativeDolbeault.read gx h D₀ q e
  let iso := idealLineIso hi bx by'
  have hinj : Function.Injective (J.twisted 0).laplacian := by
    rw [J.twisted_zero]
    exact D.laplacian_injective (f.classOf iso bx) (f.exactness iso bx) hw
  let g := SobolevMatch.metric T gx h
  have hm : FiberMetric T g gx h := metric_spec T gx h
  let R := fromFrames bx T hΦ
  have he (u v) : C₀.sobolevMetricInner P₀ g (R.density gx) u v = D.mid.pair u v :=
    (SobolevMatch.pair T P₀ g gx h D₀ hΦ hm u v).trans
      (NativeDolbeault.middle_pair gx h D₀ q e u v).symm
  exact K.frames.green_dependence C₀ P₀ g (R.density gx)
    (metric_smooth T g gx h hm) (R.smooth gx) he hinj

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.green_product
