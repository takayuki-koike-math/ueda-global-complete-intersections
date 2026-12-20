import SobolevGreen
import Step2Limit
import OrthogonalLimit

/-! # From Sobolev perturbations to the two coefficient limits -/
namespace KT3
open Filter Topology DolbeaultComplex
open scoped Topology
noncomputable section
set_option maxHeartbeats 650000

variable {H E W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℂ E] [AddCommGroup W] [Module ℂ W]
  {V : Submodule ℂ H} {η : ℕ → H}

structure EllipticFamily (V : Submodule ℂ H) (E W : Type)
    [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W] [TopologicalSpace E] where
  F : Type
  [fg : AddCommGroup F]
  [fm : Module ℂ F]
  [ft : TopologicalSpace F]
  [fa : IsTopologicalAddGroup F]
  [fs : ContinuousSMul ℂ F]
  Z : Type
  [zg : AddCommGroup Z]
  [zm : Module ℂ Z]
  C : V → DolbeaultComplex E F Z
  classOf : LinearMap.ker (C 0).δ →ₗ[ℂ] W
  exactness : Function.Exact (C 0).toCycles classOf
  S : Type
  dom : S → Type
  tgt : S → Type
  [dg : ∀ s, NormedAddCommGroup (dom s)]
  [dm : ∀ s, NormedSpace ℂ (dom s)]
  [dc : ∀ s, CompleteSpace (dom s)]
  [tg : ∀ s, NormedAddCommGroup (tgt s)]
  [tm : ∀ s, NormedSpace ℂ (tgt s)]
  [tc : ∀ s, CompleteSpace (tgt s)]
  M : ∀ s, SobolevModel C (dom s) (tgt s)
  inducing : IsInducing (fun x : F => fun s => (M s).dom x)
  kernel : ∀ s u, (M s).L 0 u = 0 → ∃ x : F, (M s).dom x = u
  index : ∀ s, Function.Injective ((M s).L 0) → Function.Surjective ((M s).L 0)
  order : S
  regular : ∀ᶠ a in 𝓝 0, (M order).RegularAt a
  twist : ∀ σ : E, ∃ B : V →ₗ⋆[ℂ] F, ∀ᶠ a in 𝓝 0, (C a).d σ = (C 0).d σ - B a
  adjoint : Continuous (C 0).dStar
  T : V →ₗ[ℂ] F →ₗ[ℂ] E
  bounded : ∀ a, Continuous (T a)
  variation : ∀ᶠ a in 𝓝 0, (C a).dStar = (C 0).dStar - T a

attribute [instance] EllipticFamily.fg EllipticFamily.fm EllipticFamily.ft EllipticFamily.fa
  EllipticFamily.fs EllipticFamily.zg EllipticFamily.zm EllipticFamily.dg EllipticFamily.dm
  EllipticFamily.dc EllipticFamily.tg EllipticFamily.tm EllipticFamily.tc

def OrthogonalLimit.parameter (L : OrthogonalLimit V η) (n : ℕ) : V :=
  ⟨L.a (L.φ n),L.a_mem _⟩

theorem OrthogonalLimit.parameter_limit (L : OrthogonalLimit V η) :
    Tendsto L.parameter atTop (𝓝 0) := by
  apply tendsto_subtype_rng.mpr
  exact L.a_zero.comp L.strict.tendsto_atTop

theorem EllipticFamily.sequence [FiniteDimensional ℂ H]
    (D : EllipticFamily V E W) (hw : Subsingleton W)
    (L : OrthogonalLimit V η) (σ : E) (hσ : (D.C 0).d σ = 0) :
    ∃ u : ℕ → E, Tendsto u atTop (𝓝 σ) ∧
      ∀ᶠ n in atTop, (D.C (L.parameter n)).d (u n) = 0 := by
  obtain ⟨B,hB⟩ := D.twist σ
  obtain ⟨t,_,ht,hc⟩ := deformation_flat D.C D.classOf D.exactness hw D.M D.inducing
    D.kernel D.index D.order D.regular σ hσ B hB D.adjoint D.T D.bounded D.variation
  exact ⟨t ∘ L.parameter, hc.comp L.parameter_limit,L.parameter_limit.eventually ht⟩

/-- Boundary restriction and local smooth numerators are evaluated on
the same deformed sequence. The limiting values are evaluated at σ. -/
structure CoefficientModel (E : Type) [TopologicalSpace E]
    (u : ℕ → E) (σ : E) (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    (boundary bulk : ℕ → H → ℂ) (final : H → ℂ) where
  X : Type
  Y : Type
  [tx : TopologicalSpace X]
  [ty : TopologicalSpace Y]
  [cx : CompactSpace X]
  [cy : CompactSpace Y]
  J : Type
  K : Type
  s : Finset J
  t : Finset K
  bd : J → Step2Weight X 1
  inside : K → Step2Weight Y 0
  partition : (∑ j ∈ s, (bd j).weight) = 1
  ξ : E → C(X,ℂ)
  α : K → E → C(Y,ℂ)
  smoothBoundary : ContinuousAt ξ σ
  smoothBulk : ∀ k ∈ t, ContinuousAt (α k) σ
  I : H →L[ℝ] C(X,ℂ) →L[ℝ] ℂ
  bulkMap : H →L[ℝ] C(Y,ℂ) →L[ℝ] ℂ
  boundaryEq : ∀ᶠ n in atTop, ∀ v,
    boundary n v = I v ((∑ j ∈ s, (bd j).product n) * ξ (u n))
  bulkEq : ∀ᶠ n in atTop, ∀ v,
    bulk n v = bulkMap v (∑ k ∈ t, (inside k).product n * α k (u n))
  finalEq : ∀ v, final v = I v (ξ σ)

attribute [instance] CoefficientModel.tx CoefficientModel.ty CoefficientModel.cx CoefficientModel.cy
section
variable {B D : Type} [TopologicalSpace B] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {u : ℕ → B} {σ : B} {bd vol : ℕ → D → ℂ} {f : D → ℂ}

def CoefficientModel.toData (M : CoefficientModel B u σ D bd vol f)
    (hu : Tendsto u atTop (𝓝 σ)) : Step2Data D bd vol f :=
  ⟨M.X,M.Y,M.J,M.K,M.s,M.t,M.bd,M.inside,M.partition,
    M.ξ ∘ u,M.ξ σ,fun k => M.α k ∘ u,fun k => M.α k σ,
    M.smoothBoundary.tendsto.comp hu,
    fun k hk => (M.smoothBulk k hk).tendsto.comp hu,
    M.I,M.bulkMap,M.boundaryEq,M.bulkEq,M.finalEq⟩

end
end
end KT3
#print axioms KT3.OrthogonalLimit.parameter_limit
#print axioms KT3.EllipticFamily.sequence
#print axioms KT3.CoefficientModel.toData
