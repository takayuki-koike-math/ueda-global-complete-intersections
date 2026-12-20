import PanelNormalization
import PanelTubeData
import UniformTubeData
import TwistedEstimate

/-! # Proposition 4.1 reduced to the analytic family and the local Step 2 construction -/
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

/-- The only realization required of the sequence is the one for
the regularized forms. All trace and integration comparisons are derived. -/
def PanelRealization {W : Type} [AddCommGroup W] [Module ℂ W]
    (gauge : Space gy → Cech.Class Y Torus)
    (D : EllipticFamily (KahlerOne.image gy (KahlerOne.sections i bx by')) E W)
    (represent : Serre.Group AX (pole i bx) q → E) : Prop :=
  ∀ (s : ∀ n, F.Example n) (b : J → ℕ → ℂ),
    (∀ j, LocalRate s j (b j)) →
    ∀ (k : ℕ) (η : ℕ → Space gy), Tendsto η atTop (𝓝 0) →
    (∀ n, gauge (η n) = Cech.classOf F.cover (F.edge (s (n+k)).q) (F.closed _)) →
    ∀ (L : OrthogonalLimit (KahlerOne.image gy (KahlerOne.sections i bx by')) η)
      (ξ : Serre.Group AX (pole i bx) q) (u : ℕ → E),
    Tendsto u atTop (𝓝 (represent ξ)) →
    (∀ᶠ n in atTop, (D.C (L.parameter n)).d (u n) = 0) →
    let P := (linearCover hi gx by').panels gy
    let Ξ := CanonicalDual.representative (idealLineIso hi bx by') bx q ξ
    P.StepTwo u (represent ξ) L Ξ.val (holomorphic gy L.v)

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

theorem uniform_of_panels
    (conn : ∀ j, IsConnected (U j : Set Y))
    (noExt : ∀ m : ℕ, 0 < m → ∀ u,
      pullUnit i u ≠ m • Cech.classOf F.cover F.normal F.closedN)
    {C : Primitive.Charts J (ComplexTangent.H (q+1+1))}
    (a : F.CotangentCharts i bx by' (KahlerOne.sections i bx by') C)
    (charts :
      let b := (poleParameter hi gx hx gy).twist R h₁ h₂
      let L := K₀.serreFamily C₀ P₀ (idealLineIso hi bx by') bx R b g ρ hg hρ pair prev
      let r₀ := KahlerOne.square i gx hx gy hy (KahlerOne.sections i bx by') (KahlerOne.compat_sections i gx hx gy hy)
      F.PanelRealization hi gx gy (HodgeGauge.gauge (realEquiv gy hy) r₀) L
        (fun ξ => (R.atZero C₀ b).prev.symm
          (CanonicalDual.representative (idealLineIso hi bx by') bx q ξ).val)) :
    F.Uniform := by
  let b := (poleParameter hi gx hx gy).twist R h₁ h₂
  let L := K₀.serreFamily C₀ P₀ (idealLineIso hi bx by') bx R b g ρ hg hρ pair prev
  have := KahlerOne.finite gy
  let r₀ := KahlerOne.square i gx hx gy hy (KahlerOne.sections i bx by')
    (KahlerOne.compat_sections i gx hx gy hy)
  have hw := (F.lemma43 (pullUnit i) noExt r₀ (a.toFormCharts gx hx gy)
    hi by' gx (compareDirect i) (compare_restrict i)).2.2.2
  let R₀ := metricTraceDuality hi gx hx gy hy
  let eX := realEquiv gx hx
  let eY := realEquiv gy hy
  let rep := fun ξ => (R.atZero C₀ b).prev.symm
    (CanonicalDual.representative (idealLineIso hi bx by') bx q ξ).val
  refine F.uniform_of_tube_data conn (HodgeGauge.form eY r₀) _ (HodgeGauge.hodge eY r₀)
    (pullUnit i) noExt r₀ R₀ (HodgeGauge.gaugeX eX r₀)
    (HodgeGauge.comm eX eY r₀ (pullReal i) (pull_real i) (pullUnit i) (pull_turn i))
    L hw rep ((R.atZero C₀ b).closed (idealLineIso hi bx by') bx) ?_
  intro s c hc k η ht hg M ξ u hu hcl
  let P := (linearCover hi gx by').panels gy
  let Ξ := CanonicalDual.representative (idealLineIso hi bx by') bx q ξ
  let θ := traceCycle hi Ξ
  let v := holomorphic gy M.v
  have h := P.tubeData u (rep ξ) M Ξ.val v hu hy θ rfl (charts s c hc k η ht hg M ξ u hu hcl)
  have hv : antiClass by' (antiCycle gy hy v) = hodge gy hy M.v :=
    (dol_eq _ by').trans (conjugate_class gy hy _).symm
  have hθ : CanonicalDual.project (iso A) by' q θ = R₀.residue ξ :=
    (metric_trace_project hi gx hx gy hy Ξ).trans
      (congrArg _ (CanonicalDual.represents (idealLineIso hi bx by') bx q ξ))
  rw [testFirst_pairing,hv,hθ] at h
  exact h

end
end KT3.LaurentFamily

#print axioms KT3.LaurentFamily.PanelRealization
#print axioms KT3.LaurentFamily.uniform_of_panels
