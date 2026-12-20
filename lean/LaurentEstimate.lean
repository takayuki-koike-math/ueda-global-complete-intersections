import PanelEstimate
import RotatedSequence

/-! # Conditional estimate via the constructed Step 2 forms -/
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
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000



open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual HolBundle
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
open AnalyticGeometry.Picard.Torus (realEquiv)

namespace KT3.LaurentFamily
noncomputable section

open KahlerOne
variable {E : Type} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
  [CompleteSpace E] [FirstCountableTopology E] [ContinuousSMul ℂ E]
  {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [PreconnectedSpace X]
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

/-- Input still needed for the chosen subsequence: adapted coordinates and
scalar frame transitions, and estimates for the two constructed tests. -/
def LaurentRealization
    (gauge : Space gy → Cech.Class Y Torus)
    (read : E → PoleForm hi bx by')
    (represent : Serre.Group AX (pole i bx) q → E) : Prop :=
  ∀ (s : ∀ n, F.Example n) (b : J → ℕ → ℂ),
    ∀ hb : ∀ j, LocalRate s j (b j),
    ∀ (k : ℕ) (η : ℕ → Space gy), Tendsto η atTop (𝓝 0) →
    (∀ n, gauge (η n) = Cech.classOf F.cover (F.edge (s (n+k)).q) (F.closed _)) →
    ∀ (L : OrthogonalLimit (KahlerOne.image gy (KahlerOne.sections i bx by')) η)
      (ξ : Serre.Group AX (pole i bx) q) (u : ℕ → E),
    Tendsto u atTop (𝓝 (represent ξ)) →
    let lift := formLift gy (KahlerOne.sections i bx by')
    ∀ hc : ∀ᶠ n in atTop, StepTwo.ClosedAt hx (read ∘ u) lift L n,
    let P := (linearCover hi gx by').panels gy
    let Ξ := CanonicalDual.representative (idealLineIso hi bx by') bx q ξ
    StepTwo.Estimates hx (read ∘ u) u (represent ξ) P Ξ.val L lift hb k hc

variable {n r : ℕ} [ChartedSpace (Fin n → ℝ) X]
    {B : X → Type} [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x, Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ X]
    (C₀ : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P₀ : SquareSmoothPartition (E := Fin n → ℝ) (fun j => (C₀.chart j).source))




variable {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    {D : DolbeaultComplex E C₀.compatible Z}
    (R : DolbeaultRead D (idealLine hi bx by') (q+1+1) q)

variable (h₁ : ∀ a y, ∃ x, ∀ u, D.mid.pair
      ((poleParameter hi gx hx gy).prevAction R a u) y = D.prev.pair u x)
    (h₂ : ∀ a y, ∃ x, ∀ u, D.next.pair
      ((poleParameter hi gx hx gy).midAction R a u) y = D.mid.pair u x)
    (K₀ : TwistedFrames C₀ ((poleParameter hi gx hx gy).twist R h₁ h₂))
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B) (ρ : C₀.PositiveChartDensity)
    (hg : C₀.SmoothHermitian g) (hρ : C₀.SmoothDensity ρ)
    (pair : ∀ u v, C₀.sobolevMetricInner P₀ g ρ u v = D.mid.pair u v)
    (prev : ∀ u, Continuous (D.prev.pair u))

include P₀ K₀ g ρ hg hρ pair prev in
theorem uniform_of_laurent_charts
    (conn : ∀ j, IsConnected (U j : Set Y))
    (noExt : ∀ m : ℕ, 0 < m → ∀ u,
      pullUnit i u ≠ m • Cech.classOf F.cover F.normal F.closedN)
    {C : Primitive.Charts J (ComplexTangent.H (q+1+1))}
    (a : F.CotangentCharts i bx by' (KahlerOne.sections i bx by') C)
    (charts :
      let b := (poleParameter hi gx hx gy).twist R h₁ h₂
      let r₀ := KahlerOne.square i gx hx gy hy (KahlerOne.sections i bx by') (KahlerOne.compat_sections i gx hx gy hy)
      F.LaurentRealization hi gx hx gy (HodgeGauge.gauge (realEquiv gy hy) r₀) R.prev
        (fun ξ => (R.atZero C₀ b).prev.symm
          (CanonicalDual.representative (idealLineIso hi bx by') bx q ξ).val)) :
    F.Uniform := by
  refine F.uniform_of_panels hi gx hx gy hy C₀ P₀ R h₁ h₂ K₀ g ρ hg hρ pair prev
    conn noExt a ?_
  intro twist family square₀ s c hc k η ht hη L ξ u hu hcl
  let lift := formLift gy (KahlerOne.sections i bx by')
  have he : ∀ᶠ n in atTop, StepTwo.ClosedAt (hi := hi) (i := i) hx (R.prev ∘ u) lift L n := by
    filter_upwards [hcl] with n hn
    change D.d (u n) - (poleParameter hi gx hx gy).prevAction R (L.parameter n) (u n) = 0 at hn
    change (CanonicalDual.dualPresentation (idealLine hi bx by')).dbar ⊤ (q+1+1) q (R.prev (u n)) =
      (poleParameter hi gx hx gy).wedge (q+1+1) q (L.parameter n) (R.prev (u n))
    rw [← R.read_d,sub_eq_zero.mp hn,AntiParameter.read_prev]
  exact StepTwo.of_estimates (k := k) (P := (linearCover hi gx by').panels gy)
    (CanonicalDual.representative (idealLineIso hi bx by') bx q ξ).val hx
    (R.prev ∘ u) u ((R.atZero C₀ twist).prev.symm
      (CanonicalDual.representative (idealLineIso hi bx by') bx q ξ).val) hc he
    (charts s c hc k η ht hη L ξ u hu he)

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.LaurentRealization
#print axioms KT3.LaurentFamily.uniform_of_laurent_charts
