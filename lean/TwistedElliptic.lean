import AnnsElliptic
import TwistedOperators
import ANNS.ChapterI.FrechetClosedGraph
import ANNS.ChapterI.SobolevMetricCompletion

/-! # A concrete input to the Green correction in Proposition 4.1

The topology on smooth sections is the ANNS Fréchet topology. Continuity
of the two formal adjoints follows from a closed graph argument testing
against the fixed metric. The order-two operator and continuity in every
Sobolev norm are constructed from the two first-order systems.
-/
namespace KT3
open ANNS ANNS.SmoothBundle ANNS.SmoothBundle.CoordinateCover
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000


section
variable {E F : Type} [AddCommGroup E] [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [CompleteSpace E] [FirstCountableTopology E]
    [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
    [UniformSpace F] [IsUniformAddGroup F] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ F]
    [CompleteSpace F] [FirstCountableTopology F] [T2Space F]

theorem L2Pairing.continuous_adjoint (P : L2Pairing E) (Q : L2Pairing F)
    (hp : ∀ u, Continuous (P.pair u)) (hq : ∀ v, Continuous (Q.pair v))
    (d : E →ₗ[ℂ] F) (s : F →ₗ[ℂ] E) (h : ∀ u v, Q.pair (d u) v = P.pair u (s v)) :
    Continuous s := by
  apply FrechetClosedGraph.continuous_of_graph_closed (s.restrictScalars ℝ)
  have hc : IsClosed {z : F × E | ∀ u, P.pair u z.2 = Q.pair (d u) z.1} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun u =>
      isClosed_eq ((hp u).comp continuous_snd) ((hq _).comp continuous_fst)
  convert hc using 1
  ext z
  change z.2 = s z.1 ↔ ∀ u, P.pair u z.2 = Q.pair (d u) z.1
  exact ⟨fun hz u => by rw [hz,h], fun hz => P.ext_right fun u => (hz u).trans (h u _)⟩

end

variable {n r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin n → ℝ) X]
    {B : X → Type} [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x, Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    [T2Space X] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ X] [CompactSpace X]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j => (C.chart j).source))


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {V : Submodule ℂ H} {E Z W : Type} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]
    {D : DolbeaultComplex E C.compatible Z}
    {A : FlatTwist D V} (R : TwistedFrames C A)

omit [T2Space X] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ X] [CompactSpace X] in
theorem TwistedFrames.continuous_sobolev (k : ℕ) :
    Continuous (fun a => C.differentialSobolev P (R.pde a a) k) :=
  A.continuous_mixed (C.sobolevInclusion P (k+2)) (C.sobolevInclusion P k)
    (C.sobolevInclusion_dense P (k+2))
    (fun a b => C.differentialSobolev P (R.pde a b) k)
    (fun a b x => C.differentialSobolev_inclusion P (R.pde a b) k x)

variable (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B) (ρ : C.PositiveChartDensity)

omit [∀ x, Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    [T2Space X] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ X] [CompactSpace X] in
theorem AnnsElliptic.continuous_pair (u : C.compatible) :
    Continuous (C.sobolevMetricInner P g ρ u) := by
  have hc : Continuous (C.metricInclusion P g ρ) := by
    have he : C.metricInclusion P g ρ = (C.sobolevToMetric P g ρ).toLinearMap.comp
        (C.sobolevInclusion P 0) :=
      LinearMap.ext fun v => (C.sobolevToMetric_inclusion P g ρ v).symm
    rw [he]
    exact (C.sobolevToMetric P g ρ).continuous.comp (C.sobolevInclusion_continuous P 0)
  have he : C.sobolevMetricInner P g ρ u =
      fun v => inner ℂ (C.metricInclusion P g ρ u) (C.metricInclusion P g ρ v) :=
    funext fun v => (C.metricInclusion_inner P g ρ u v).symm
  rw [he]
  exact continuous_const.inner hc

variable [Module ℝ E] [IsScalarTower ℝ ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [CompleteSpace E] [FirstCountableTopology E]

/-- The fixed integral pairing and the three frames determine the family.
All hypotheses about parameter variation, ellipticity and Sobolev operator
norms in the general constructor have been discharged. -/
def TwistedFrames.family (hg : C.SmoothHermitian g) (hρ : C.SmoothDensity ρ)
    (pair : ∀ u v, C.sobolevMetricInner P g ρ u v = D.mid.pair u v)
    (prev : ∀ u, Continuous (D.prev.pair u))
    (classOf : LinearMap.ker (A.twisted 0).δ →ₗ[ℂ] W)
    (exactness : Function.Exact (A.twisted 0).toCycles classOf) :
    EllipticFamily V E W := by
  have mid (u : C.compatible) : Continuous (D.mid.pair u) := by
    have he : ⇑(D.mid.pair u) = C.sobolevMetricInner P g ρ u :=
      funext fun v => (pair u v).symm
    rw [he]
    exact AnnsElliptic.continuous_pair C P g ρ u
  refine EllipticFamily.ofANNS C P A.twisted (fun a => R.pde a a)
    (Eventually.of_forall R.pde_map)
    (fun k => (R.continuous_sobolev C P k).continuousAt)
    (Eventually.of_forall fun a => R.elliptic a a) g ρ hg hρ pair classOf exactness
    ?_ ?_ A.wStar ?_ ?_
  · intro σ
    obtain ⟨b,hb⟩ := A.wedge_at σ
    refine ⟨b,Eventually.of_forall fun a => ?_⟩
    rw [A.twisted_zero,hb]
  · rw [A.twisted_zero]
    exact D.prev.continuous_adjoint D.mid prev mid _ _ D.adjoint
  · intro a
    exact D.prev.continuous_adjoint D.mid prev mid _ _ (A.adjoint a)
  · apply Eventually.of_forall
    intro a
    rw [A.twisted_zero]
    rfl

end
end KT3

#print axioms KT3.L2Pairing.continuous_adjoint
#print axioms KT3.AnnsElliptic.continuous_pair
#print axioms KT3.TwistedFrames.continuous_sobolev
#print axioms KT3.TwistedFrames.family
