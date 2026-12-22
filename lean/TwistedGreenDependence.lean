import TwistedGreenInverse
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # §4.2. One parameter neighborhood for the Green operators at all orders -/

namespace KT3
open ANNS ANNS.SmoothBundle ANNS.SmoothBundle.CoordinateCover
open Set Function Filter Topology Bundle TopologicalSpace
open scoped ContDiff Manifold
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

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
    {V : Submodule ℂ H} {E Z : Type} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup Z] [Module ℂ Z]
    {D : DolbeaultComplex E C.compatible Z}
    {A : FlatTwist D V} (R : TwistedFrames C A)

variable (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B) (ρ : C.PositiveChartDensity)
    (hg : C.SmoothHermitian g) (hρ : C.SmoothDensity ρ)
    (pair : ∀ u v, C.sobolevMetricInner P g ρ u v = D.mid.pair u v)

namespace TwistedFrames

/-- A single inverse on smooth forms. Its extensions from H^k to H^(k+2)
are smooth in operator norm on the same neighborhood for every k. -/
def SmoothGreen : Prop :=
  ∃ G : V → C.compatible →ₗ[ℂ] C.compatible, ∀ᶠ a in 𝓝 0,
    LeftInverse (G a) (A.twisted a).laplacian ∧
    RightInverse (G a) (A.twisted a).laplacian ∧
    ∀ k : ℕ,
      (C.differentialSobolev P (R.pde a a) k).IsInvertible ∧
      ContDiffAt ℝ ∞ (fun b => (C.differentialSobolev P (R.pde b b) k).inverse) a ∧
      ∀ f : C.compatible,
        C.sobolevInclusion P (k+2) (G a f) =
          (C.differentialSobolev P (R.pde a a) k).inverse (C.sobolevInclusion P k f) ∧
        ContDiffAt ℝ ∞ (fun b => C.sobolevInclusion P (k+2) (G b f)) a

private theorem eval_smooth
    {Y U W : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
    (T : Y → U →L[ℂ] W) (a : Y) (ht : ContDiffAt ℝ ∞ T a) (f : U) :
    ContDiffAt ℝ ∞ (fun b => T b f) a :=
  (((ContinuousLinearMap.apply ℂ W f).restrictScalars ℝ).contDiff.contDiffAt).comp a ht

include hg hρ pair in
theorem green_dependence (hi : Injective (A.twisted 0).laplacian) :
    R.SmoothGreen C P := by
  let M := AnnsElliptic.model C P A.twisted (fun a => R.pde a a)
    (Eventually.of_forall R.pde_map)
    (fun k => (R.continuous_sobolev C P k).continuousAt) 0
  have hi₀ : (M.L 0).IsInvertible := R.invertible_sobolev C P g ρ hg hρ pair hi 0
  have hreg : ∀ᶠ a in 𝓝 0, M.RegularAt a :=
    AnnsElliptic.regular C P A.twisted (fun a => R.pde a a)
      (Eventually.of_forall R.pde_map)
      (fun k => (R.continuous_sobolev C P k).continuousAt)
      (Eventually.of_forall fun a => R.elliptic a a) 0
  obtain ⟨G,hG⟩ := M.smooth_green hi₀ hreg
  have hinj : ∀ᶠ a in 𝓝 0, Injective (A.twisted a).laplacian := by
    filter_upwards [(DolbeaultComplex.banach_inverse M.continuous hi₀).1,M.compatible]
      with a ha hc
    intro u v he
    apply C.sobolevInclusion_injective P (0+2)
    apply ha.injective
    change M.L a (M.dom u) = M.L a (M.dom v)
    rw [hc u,hc v,he]
  have hinv : ∀ᶠ a in 𝓝 0, ∀ k, (C.differentialSobolev P (R.pde a a) k).IsInvertible :=
    hinj.mono fun _ ha => R.invertible_sobolev C P g ρ hg hρ pair ha
  have heq : ∀ᶠ a in 𝓝 0, ∀ (k : ℕ) (f : C.compatible),
      C.sobolevInclusion P (k+2) (G a f) =
        (C.differentialSobolev P (R.pde a a) k).inverse (C.sobolevInclusion P k f) := by
    filter_upwards [hG,hinv] with a ha hia
    intro k f
    apply Eq.symm
    apply (hia k).inverse_apply_eq.mpr
    rw [C.differentialSobolev_inclusion,R.pde_map,ha f]
  refine ⟨G,?_⟩
  filter_upwards [hG,hinj,hinv,heq,eventually_eventually_nhds.mpr heq]
    with a ha hia hka hea hnear
  refine ⟨fun f => hia (ha _),ha,?_⟩
  intro k
  have hs := R.smooth_inverse_at C P k (hka k)
  refine ⟨hka k,hs,?_⟩
  intro f
  refine ⟨hea k f,?_⟩
  apply (eval_smooth (fun b => (C.differentialSobolev P (R.pde b b) k).inverse)
    a hs (C.sobolevInclusion P k f)).congr_of_eventuallyEq
  filter_upwards [hnear] with b hb
  exact hb k f

end TwistedFrames
end
end KT3

#print axioms KT3.TwistedFrames.green_dependence
