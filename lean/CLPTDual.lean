import CLPTNative
import AdaptedEstimate

/-! # Small flat twists of the dual Dolbeault complex of the ideal line -/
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
set_option maxHeartbeats 1100000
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
section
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
    (K : T.LocalOperators D₀ gx h α le_rfl)
    (hΦ : ∀ j, MeasureTheory.MeasurePreserving (T.realCoord j) MeasureTheory.volume MeasureTheory.volume)

open StepTwo SobolevMatch
include P₀ K hΦ in
theorem exact_of_local (hz : Subsingleton (Serre.Group AX (IdealSequence.sheaf i) 1)) :
    ∀ᶠ a in 𝓝 0, α.ExactAt q a := by
  let g := SobolevMatch.metric T gx h
  have hm : FiberMetric T g gx h := metric_spec T gx h
  let R := fromFrames bx T hΦ
  exact native_exact hi gx α C₀ P₀ h D₀ (T.equiv D₀)
    K.frames g (R.density gx) (metric_smooth T g gx h hm) (R.smooth gx)
    (SobolevMatch.pair T P₀ g gx h D₀ hΦ hm) hz
end

section
variable {n r : ℕ} [ChartedSpace (Fin n → ℝ) X]
    {B : X → Type} [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x, Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ X]
    (C₀ : CoordinateCover (E := Fin n → ℝ) (r := r) B)


open HolBundle.Presentation
variable [MeasurableSpace X] [BorelSpace X]
    (h : (CanonicalDual.dualPresentation (idealLine hi bx by')).Metric)
    (D₀ : FormTopology.Cover (CanonicalDual.dualPresentation (idealLine hi bx by')))
    (T : SobolevFrames C₀ (CanonicalDual.dualPresentation (idealLine hi bx by')) (q+1+1) (q+1))

open StepTwo SobolevMatch
include gx h D₀ T in
theorem exact_of_frames (hz : Subsingleton (Serre.Group AX (IdealSequence.sheaf i) 1)) :
    ∀ᶠ a in 𝓝 0, α.ExactAt q a := by
  obtain ⟨P₀⟩ := SquareSmoothPartition.exists_of_open_cover (E := Fin n → ℝ)
    (fun j => (T.standardCover.chart j).source)
    (fun j => (T.standardCover.chart j).open_source) T.standardCover.covers
  let K := T.standard.operatorsFromForms D₀ gx h α
    le_rfl T.standard_preserving
  exact exact_of_local hi gx α T.standardCover P₀ h D₀ T.standard K T.standard_preserving hz
end

open HolBundle.Presentation
include gx in
theorem exact_dual (hz : Subsingleton (Serre.Group AX (IdealSequence.sheaf i) 1)) :
    ∀ᶠ a in 𝓝 0, α.ExactAt q a := by
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let := Atlas.Paired.charted bx
  let := Atlas.Paired.smooth bx ∞
  let L := CanonicalDual.dualPresentation (idealLine hi bx by')
  let h := L.metric_exists_countable.some
  let D := FormTopology.canonical L
  let := FrameTransition.smooth_native bx D (q+1+1) (q+1)
  exact exact_of_frames hi gx α (FrameTransition.coverNative bx D (q+1+1) (q+1))
    h D (FrameTransition.frames bx D (q+1+1) (q+1)) hz

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.exact_of_local
#print axioms KT3.CI.CLPT.exact_of_frames
#print axioms KT3.CI.CLPT.exact_dual
