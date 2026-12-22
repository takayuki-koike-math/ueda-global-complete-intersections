import CLPTGreen
import TwistedStep

/-! # Vanishing for the dual complex in a neighborhood of zero -/
open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open ANNS ANNS.SmoothBundle ANNS.SmoothBundle.CoordinateCover
open Filter Topology Bundle
open scoped ContDiff Manifold Classical

namespace KT3
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8100
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000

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
    [AddCommGroup Z] [Module ℂ Z] [Module ℝ E] [IsScalarTower ℝ ℂ E]
    [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [CompleteSpace E] [FirstCountableTopology E]
    {D : DolbeaultComplex E C.compatible Z}
    {A : Atlas X} {M : Serre.Coefficients A} {q : ℕ} {L : HolBundle.Object A 1}
    (e : M ≅ L.sheaf) (b : A.Pure (q+1+1))
    (R : DolbeaultRead D L (q+1+1) q)
    (J : FlatTwist D V) (K : TwistedFrames C J)
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B) (ρ : C.PositiveChartDensity)
    (hg : C.SmoothHermitian g) (hρ : C.SmoothDensity ρ)
    (pair : ∀ u v, C.sobolevMetricInner P g ρ u v = D.mid.pair u v)
    (prev : ∀ u, Continuous (D.prev.pair u))


open CanonicalDual

def AntiParameter.ExactAt {X : Type} [TopologicalSpace X] {A : Atlas X}
    {L : HolBundle.Object A 1} {V : Type} [AddCommGroup V] [Module ℂ V]
    (α : AntiParameter L V) (q : ℕ) (a : V) : Prop :=
  ∀ u : (dualPresentation L).Form ⊤ (q+1+1) (q+1),
    (dualPresentation L).dbar ⊤ (q+1+1) (q+1) u = α.wedge (q+1+1) (q+1) a u →
      ∃ v, (dualPresentation L).dbar ⊤ (q+1+1) q v - α.wedge (q+1+1) q a v = u

variable (α : AntiParameter L V)
    (h₁ : ∀ a y, ∃ x, ∀ u, D.mid.pair (α.prevAction R a u) y = D.prev.pair u x)
    (h₂ : ∀ a y, ∃ x, ∀ u, D.next.pair (α.midAction R a u) y = D.mid.pair u x)

include e hg hρ pair prev in
theorem AntiParameter.exact_near [ContinuousSMul ℂ E]
    (frames : TwistedFrames C (α.twist R h₁ h₂))
    (κ : Fundamental.Metric b) (hz : Subsingleton (Serre.Group A M 1)) :
    ∀ᶠ a in 𝓝 0, α.ExactAt q a := by
  let J' := α.twist R h₁ h₂
  let F := frames.serreFamily C P e b R J' g ρ hg hρ pair prev
  have he : ∀ᶠ a in 𝓝 0, ∀ y, (J'.twisted a).δ y = 0 → ∃ x, (J'.twisted a).d x = y :=
    F.exact_near (CanonicalDual.twist_zero e κ (Nat.add_comm 1 (q+1)) hz)
  filter_upwards [he] with a ha
  intro u hu
  have h : (J'.twisted a).δ (R.mid.symm u) = 0 := by
    apply R.next.injective
    change R.next (D.δ (R.mid.symm u) - α.midAction R a (R.mid.symm u)) = R.next 0
    rw [map_sub,R.read_δ,α.read_mid,LinearEquiv.apply_symm_apply,hu,sub_self,map_zero]
  obtain ⟨v,hv⟩ := ha _ h
  change D.d v - α.prevAction R a v = R.mid.symm u at hv
  refine ⟨R.prev v,?_⟩
  rw [← R.read_d,← α.read_prev,← map_sub,hv,LinearEquiv.apply_symm_apply]

end
end KT3
#print axioms KT3.AntiParameter.exact_near
