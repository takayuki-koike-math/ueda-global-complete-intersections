import TwistedGreenSmooth
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # §4.2. The inverse on the ANNS Sobolev spaces for the flat twist -/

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

omit [FiniteDimensional ℂ H] in
include hg hρ pair in
/-- Elliptic regularity and the fixed metric identify invertibility
at each Sobolev order from injectivity on smooth forms alone. -/
theorem invertible_sobolev {a : V} (hi : Injective (A.twisted a).laplacian) (k : ℕ) :
    (C.differentialSobolev P (R.pde a a) k).IsInvertible := by
  let T := C.differentialSobolev P (R.pde a a) k
  have hinj : Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    obtain ⟨f,rfl⟩ := AnnsElliptic.kernel C P (R.pde a a) (by decide) (R.elliptic a a) k u hu
    unfold T at hu
    rw [C.differentialSobolev_inclusion,R.pde_map] at hu
    have hz : f = 0 := hi (((C.sobolevInclusion_injective P k)
      (hu.trans (map_zero _).symm)).trans (map_zero _).symm)
    rw [hz,map_zero]
  have hsym (f u : C.compatible) :
      C.sobolevMetricInner P g ρ ((R.pde a a).map f) u =
      C.sobolevMetricInner P g ρ f ((R.pde a a).map u) := by
    rw [pair,pair,R.pde_map,R.pde_map]
    exact (A.twisted a).laplacian_symmetric f u
  have hs := AnnsElliptic.index C P (R.pde a a) (by decide) (R.elliptic a a) k g ρ hg hρ hsym hinj
  exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hs),rfl⟩

private theorem inverse_smooth
    {Y U W : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    [NormedSpace ℝ U] [IsScalarTower ℝ ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]
    (T : Y → U →L[ℂ] W) (hT : ContDiff ℝ ∞ T) (a : Y) (hi : (T a).IsInvertible) :
    ContDiffAt ℝ ∞ (fun b => (T b).inverse) a := by
  have h : ContDiffAt ℂ ∞ ContinuousLinearMap.inverse (T a) := hi.contDiffAt_map_inverse
  exact (h.restrict_scalars ℝ).comp a hT.contDiffAt

omit [T2Space X] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ X] [CompactSpace X] in
theorem smooth_inverse_at (k : ℕ) {a : V}
    (hi : (C.differentialSobolev P (R.pde a a) k).IsInvertible) :
    ContDiffAt ℝ ∞ (fun b => (C.differentialSobolev P (R.pde b b) k).inverse) a := by
  exact inverse_smooth (fun b => C.differentialSobolev P (R.pde b b) k)
    (R.smooth_sobolev C P k) a hi

end TwistedFrames
end
end KT3

#print axioms KT3.TwistedFrames.invertible_sobolev
#print axioms KT3.TwistedFrames.smooth_inverse_at
