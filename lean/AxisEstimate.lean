import OpenWindows
import LinearTurns
import PotentialTurns
import ScalarDegreeSign
import PanelEstimate

/-! # Proposition 4.1 with the phase and integral limits derived from local data -/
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

/-- Local input independent of the sequence of twisted representatives.
Only local potentials for a real basis are needed. The hypotheses on
charts require no compact or integral limits. -/
def AxisGeometry : Prop :=
  let r₀ := KahlerOne.square i gx hx gy hy (KahlerOne.sections i bx by')
    (KahlerOne.compat_sections i gx hx gy hy)
  let eY := realEquiv gy hy
  ∃ (ι : Type) (B₀ : Module.Basis ι ℝ (Space gy)) (d : ι → Potential U),
    ∃ hd : ∀ l, HodgeGauge.Descends by' (d l).edge
      (HodgeGauge.factor⁻¹ • KahlerOne.antiCycle gy hy (holomorphic gy (B₀ l))),
    let D := LinearPotentials.ofBasis B₀ d
    let hD := LinearPotentials.compare_basis eY r₀ F.cover B₀ d
      (fun l => HodgeGauge.factor_degree_one F.cover (d l).edge (d l).closed gy hy (B₀ l) (hd l))
    ∀ (s : ∀ n, F.Example n) (b : J → ℕ → ℂ),
      (∀ j, LocalRate s j (b j)) →
      ∀ (k : ℕ) (η : ℕ → Space gy), Tendsto η atTop (𝓝 0) →
      ∀ hg : ∀ n, HodgeGauge.gauge (HodgeGauge.signed eY) r₀ (η n) =
        Cech.classOf F.cover (F.edge (s (n+k)).q) (F.closed _),
      ∀ L : OrthogonalLimit (KahlerOne.image gy (KahlerOne.sections i bx by')) η,
      let T : ∀ n, Turns s (n+k) := fun n =>
        (D.atForm (η n)).turns eY r₀ (η n) (hD (η n)) (hg n)
      StepTwo.OpenSupply b ((linearCover hi gx by').panels gy) L
        (formLift gy (KahlerOne.sections i bx by')) T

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
theorem uniform_of_axis_charts
    (conn : ∀ j, IsConnected (U j : Set Y))
    (noExt : ∀ m : ℕ, 0 < m → ∀ u,
      pullUnit i u ≠ m • Cech.classOf F.cover F.normal F.closedN)
    {C : Primitive.Charts J (ComplexTangent.H (q+1+1))}
    (a : F.CotangentCharts i bx by' (KahlerOne.sections i bx by') C)
    (hread : ∀ Q : ResidueStalks.Patch i bx by', PoleChart.PointRead hi Q R.prev)
    (charts : F.AxisGeometry hi gx hx gy hy) :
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
  let rep := fun ξ => R.prev.symm
    (CanonicalDual.representative (idealLineIso hi bx by') bx q ξ).val
  refine F.uniform_of_tube_data conn (HodgeGauge.form (HodgeGauge.signed eY) r₀) _ (HodgeGauge.hodge (HodgeGauge.signed eY) r₀)
    (pullUnit i) noExt r₀ R₀ (HodgeGauge.gaugeX (HodgeGauge.signed eX) r₀)
    (HodgeGauge.signed_comm eX eY r₀ (pullReal i) (pull_real i) (pullUnit i) (pull_turn i))
    L hw rep ?_ ?_
  · intro ξ
    change (b.twisted 0).d (rep ξ) = 0
    rw [b.twisted_zero]
    exact R.closed (idealLineIso hi bx by') bx ξ
  intro s c hc k η ht hg M ξ u hu hcl
  let P := (linearCover hi gx by').panels gy
  let Ξ := CanonicalDual.representative (idealLineIso hi bx by') bx q ξ
  let θ := traceCycle hi Ξ
  let v := holomorphic gy M.v
  let lift := formLift gy (KahlerOne.sections i bx by')
  have he : ∀ᶠ n in atTop, StepTwo.ClosedAt (hi := hi) (i := i) hx (R.prev ∘ u) lift M n := by
    filter_upwards [hcl] with n hn
    change D.d (u n) - (poleParameter hi gx hx gy).prevAction R (M.parameter n) (u n) = 0 at hn
    change (CanonicalDual.dualPresentation (idealLine hi bx by')).dbar ⊤ (q+1+1) q (R.prev (u n)) =
      (poleParameter hi gx hx gy).wedge (q+1+1) q (M.parameter n) (R.prev (u n))
    rw [← R.read_d,sub_eq_zero.mp hn,AntiParameter.read_prev]
  obtain ⟨ι,B₀,d,hd,ho⟩ := charts
  let G := LinearPotentials.ofBasis B₀ d
  let hG := LinearPotentials.compare_basis eY r₀ F.cover B₀ d
    (fun l => HodgeGauge.factor_degree_one F.cover (d l).edge (d l).closed gy hy (B₀ l) (hd l))
  let T : ∀ n, Turns s (n+k) := fun n =>
    (G.atForm (η n)).turns eY r₀ (η n) (hG (η n)) (hg n)
  have hl : ∀ j x, x ∈ U j → Tendsto (fun n => (T n).log j x) atTop (𝓝 0) :=
    fun j x _ => G.tendsto ht j x
  have hs := StepTwo.OpenSupply.supply (ho s c hc k η ht hg M)
  let : T2Space E := D.prev.t2Space prev
  have lim := StepTwo.chart_limits (P := P) (lift := lift) (L := M)
    hx R.prev hread conn hc T hl hs hu he
  have eq : R.prev (rep ξ) = Ξ.val := R.prev.apply_symm_apply _
  have h := P.tubeData_of_limits M (R.prev ∘ u) Ξ.val hy θ rfl
    ((congrArg (P.ChartLimits M (R.prev ∘ u)) eq).mp lim)
  have hv : antiClass by' (antiCycle gy hy v) = hodge gy hy M.v :=
    (dol_eq _ by').trans (conjugate_class gy hy _).symm
  have hθ : CanonicalDual.project (iso A) by' q θ = R₀.residue ξ :=
    (metric_trace_project hi gx hx gy hy Ξ).trans
      (congrArg _ (CanonicalDual.represents (idealLineIso hi bx by') bx q ξ))
  rw [testFirst_pairing,hv,hθ] at h
  exact h

end
end KT3.LaurentFamily

#print axioms KT3.LaurentFamily.AxisGeometry
#print axioms KT3.LaurentFamily.uniform_of_axis_charts
