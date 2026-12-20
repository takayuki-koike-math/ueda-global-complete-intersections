import TwistedKahler
import TwistedElliptic
import TwistedAdjoints
import TwistedExterior

/-! # The parameter family of Step 1 in the ANNS Dolbeault complex

Take the line bundle presenting the ideal and the conjugates of lifted
holomorphic one-forms. The class map for the untwisted complex comes
from the ANNS quotient projection. Starting with a representative in
degree q, the construction gives a convergent family solving the twisted
Dolbeault equation, expressed back in the original ANNS forms.
-/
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

def DolbeaultRead.atZero : DolbeaultRead (J.twisted 0) L (q+1+1) q := by
  rw [J.twisted_zero]
  exact R

/-- Specialization to the same Serre twist as the residue sequence.
Here q = d - 1 and the complex dimension of X is q + 2. -/
def TwistedFrames.serreFamily : EllipticFamily V E (Serre.Group A (Serre.twist b M) (q+1)) :=
  K.family C P g ρ hg hρ pair prev ((R.atZero C J).classOf e b) ((R.atZero C J).exactness e b)

variable [ContinuousSMul ℂ E]

include hg hρ pair prev K in
theorem TwistedFrames.deform
    (hw : Subsingleton (Serre.Group A (Serre.twist b M) (q+1)))
    (ξ : Serre.Group A (Serre.twist b M) q) :
    ∃ t : V → E, R.prev (t 0) = (CanonicalDual.representative e b q ξ).val ∧
      (∀ᶠ a in 𝓝 0, (J.twisted a).d (t a) = 0) ∧
      Tendsto t (𝓝 0) (𝓝 (R.prev.symm (CanonicalDual.representative e b q ξ).val)) := by
  let σ := R.prev.symm (CanonicalDual.representative e b q ξ).val
  let F := K.serreFamily C P e b R J g ρ hg hρ pair prev
  have hσ : (F.C 0).d σ = 0 := by
    change (J.twisted 0).d σ = 0
    rw [J.twisted_zero]
    exact R.closed e b ξ
  obtain ⟨s,hs⟩ := F.twist σ
  obtain ⟨t,ht,hc,hl⟩ := DolbeaultComplex.deformation_flat F.C F.classOf F.exactness hw
    F.M F.inducing F.kernel F.index F.order F.regular σ hσ s hs F.adjoint F.T F.bounded F.variation
  exact ⟨t,(congrArg R.prev ht).trans (R.prev.apply_symm_apply _),hc,hl⟩

open AntiParameter
include hg hρ pair prev in
/-- The corrected representatives solve dbar σₐ = conjugate(lift a) ∧ σₐ.
The degree-one vanishing is the input supplied by Lemma 4.3. -/
theorem AntiParameter.stepOne
    (κ : Fundamental.Metric b) (hκ : κ.Kahler)
    (lift : V →ₗ[ℂ] KahlerOne.HolOne b)
    (h₁ : ∀ a y, ∃ x, ∀ u,
      D.mid.pair ((ofKahler L κ hκ lift).prevAction R a u) y = D.prev.pair u x)
    (h₂ : ∀ a y, ∃ x, ∀ u,
      D.next.pair ((ofKahler L κ hκ lift).midAction R a u) y = D.mid.pair u x)
    (frames : TwistedFrames C ((ofKahler L κ hκ lift).twist R h₁ h₂))
    (hz : Subsingleton (Serre.Group A M 1))
    (ξ : Serre.Group A (Serre.twist b M) q) :
    ∃ t : V → E, R.prev (t 0) = (CanonicalDual.representative e b q ξ).val ∧
      (∀ᶠ a in 𝓝 0, (CanonicalDual.dualPresentation L).dbar ⊤ (q+1+1) q (R.prev (t a)) =
        (ofKahler L κ hκ lift).wedge (q+1+1) q a (R.prev (t a))) ∧
      Tendsto t (𝓝 0) (𝓝 (R.prev.symm (CanonicalDual.representative e b q ξ).val)) := by
  have hw := CanonicalDual.twist_zero e κ (Nat.add_comm 1 (q+1)) hz
  obtain ⟨t,ht,hc,hl⟩ := frames.deform C P e b R _ g ρ hg hρ pair prev hw ξ
  refine ⟨t,ht,?_,hl⟩
  filter_upwards [hc] with a ha
  change D.d (t a) - (ofKahler L κ hκ lift).prevAction R a (t a) = 0 at ha
  rw [← R.read_d, sub_eq_zero.mp ha, AntiParameter.read_prev]

end
end KT3

#print axioms KT3.TwistedFrames.serreFamily
#print axioms KT3.TwistedFrames.deform
#print axioms KT3.AntiParameter.stepOne
