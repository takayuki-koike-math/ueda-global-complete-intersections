import DeformedSequence
import AnnsSobolevScale
import ANNS.ChapterI.EllipticMetricSymmetry
import ANNS.ChapterI.SobolevFrechetInclusion

/-!
# Elliptic input to Proposition 4.1, Step 1

We use the actual Sobolev completions and elliptic regularity of ANNS I.8.
Formal symmetry is deduced from the two Dolbeault adjoint identities.
The smooth orthogonal decomposition is needed at parameter zero only.
Surjectivity at each Sobolev order then follows by density and closed range.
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

theorem DolbeaultComplex.laplacian_symmetric
    {E F Z : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup Z] [Module ℂ Z] (D : DolbeaultComplex E F Z) (u v : F) :
    D.mid.pair (D.laplacian u) v = D.mid.pair u (D.laplacian v) := by
  rw [D.laplacian_apply, D.laplacian_apply, map_add, LinearMap.add_apply, map_add,
    D.adjoint, ← D.adjointNext]
  rw [← D.mid.symmetry (D.δStar (D.δ u)) v, ← D.adjointNext, D.next.symmetry,
    ← D.mid.symmetry u (D.d (D.dStar v)), D.adjoint, D.prev.symmetry]

variable {n r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin n → ℝ) X]
    {B : X → Type} [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x, Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    [T2Space X] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ X] [CompactSpace X]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j => (C.chart j).source))

namespace AnnsElliptic

variable {m : ℕ} (Q : C.DifferentialOperator m) (hm : 0 < m) (hell : C.IsElliptic Q)
include hm hell

/-- ANNS I.8.30 applied to zero data. -/
theorem kernel (k : ℕ) (u : C.SobolevSpace P (k+m))
    (hu : C.differentialSobolev P Q k u = 0) :
    ∃ f : C.compatible, C.sobolevInclusion P (k+m) f = u := by
  obtain ⟨f,hf,_⟩ := C.elliptic_regular_all P Q hm hell k u 0
    (hu.trans (map_zero (C.sobolevInclusion P k)).symm)
  exact ⟨f,hf⟩

/-- The Sobolev operator is onto at order k whenever it is injective.
No symmetry in the higher Sobolev inner products is required. -/
theorem index (k : ℕ)
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B) (ρ : C.PositiveChartDensity)
    (hg : C.SmoothHermitian g) (hρ : C.SmoothDensity ρ)
    (hs : ∀ f t, C.sobolevMetricInner P g ρ (Q.map f) t = C.sobolevMetricInner P g ρ f (Q.map t))
    (hi : Injective (C.differentialSobolev P Q k)) :
    Surjective (C.differentialSobolev P Q k) := by
  have hinj : Injective Q.map := by
    intro f t h
    apply C.sobolevInclusion_injective P (k+m)
    apply hi
    rw [C.differentialSobolev_inclusion, C.differentialSobolev_inclusion, h]
  have htop := (C.elliptic_metric_decomposition P g ρ Q hm hell hg hρ hs).2.1.sup_eq_top
  rw [LinearMap.ker_eq_bot.mpr hinj, bot_sup_eq] at htop
  have hr := C.differentialSobolev_closedRange P Q hm (C.elliptic_smoothEstimate P Q hm hell k)
  intro y
  apply (C.sobolevInclusion_dense P k).induction_on
    (p := fun z => ∃ u, C.differentialSobolev P Q k u = z) y hr
  intro f
  obtain ⟨t,rfl⟩ := LinearMap.range_eq_top.mp htop f
  exact ⟨_,C.differentialSobolev_inclusion P Q k t⟩
end AnnsElliptic

variable {H E W Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup Z] [Module ℂ Z] {V : Submodule ℂ H}
    (D : V → DolbeaultComplex E C.compatible Z)
    (Q : V → C.DifferentialOperator 2)
    (hQ : ∀ᶠ a in 𝓝 0, ∀ f, (Q a).map f = (D a).laplacian f)
    (hcont : ∀ k, ContinuousAt (fun a => C.differentialSobolev P (Q a) k) 0)

/-- The Sobolev model built from the actual differential extensions. -/
def AnnsElliptic.model (k : ℕ) :
    DolbeaultComplex.SobolevModel D (C.SobolevSpace P (k+2)) (C.SobolevSpace P k) where
  dom := C.sobolevInclusionCLM P (k+2)
  cod := C.sobolevInclusionCLM P k
  faithful := C.sobolevInclusionCLM_injective P k
  L a := C.differentialSobolev P (Q a) k
  continuous := hcont k
  compatible := by
    filter_upwards [hQ] with a ha
    intro f
    exact (C.differentialSobolev_inclusion P (Q a) k f).trans
      (congrArg (C.sobolevInclusion P k) (ha f))

variable (hell : ∀ᶠ a in 𝓝 0, C.IsElliptic (Q a))
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B) (ρ : C.PositiveChartDensity)
    (hg : C.SmoothHermitian g) (hρ : C.SmoothDensity ρ)
    (pair : ∀ u v, C.sobolevMetricInner P g ρ u v = (D 0).mid.pair u v)

include hell in
omit [TopologicalSpace E] in
theorem AnnsElliptic.regular (k : ℕ) :
    ∀ᶠ a in 𝓝 0, (AnnsElliptic.model C P D Q hQ hcont k).RegularAt a := by
  filter_upwards [hell] with a ha
  intro u y hu
  obtain ⟨x,hx,_⟩ := C.elliptic_regular_all P (Q a) (by decide) ha k u y hu
  exact ⟨x,hx⟩

include hQ pair in
omit [∀ x, Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    [T2Space X] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ X] [CompactSpace X] [TopologicalSpace E] in
theorem AnnsElliptic.symmetry (f t : C.compatible) :
    C.sobolevMetricInner P g ρ ((Q 0).map f) t = C.sobolevMetricInner P g ρ f ((Q 0).map t) := by
  rw [pair, pair, hQ.self_of_nhds f, hQ.self_of_nhds t]
  exact (D 0).laplacian_symmetric f t

omit [T2Space X] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ X] [CompactSpace X] in
/-- Continuity at all Sobolev orders from a finite expansion on smooth
sections. The weights may include both the parameter and its conjugate.
Only fixed differential operators are extended to the Sobolev spaces. -/
theorem AnnsElliptic.continuous_of_expansion {I : Type*} (s : Finset I)
    (T : I → C.DifferentialOperator 2) (w : I → V → ℂ)
    (hw : ∀ i ∈ s, ContinuousAt (w i) 0)
    (he : ∀ᶠ a in 𝓝 0, ∀ f, (Q a).map f = ∑ i ∈ s, w i a • (T i).map f) (k : ℕ) :
    ContinuousAt (fun a => C.differentialSobolev P (Q a) k) 0 := by
  have ht : ContinuousAt (fun a => ∑ i ∈ s, w i a • C.differentialSobolev P (T i) k) 0 :=
    tendsto_finsetSum (f := fun i a => w i a • C.differentialSobolev P (T i) k)
      (a := fun i => w i 0 • C.differentialSobolev P (T i) k) s
      (fun i hi => (hw i hi).tendsto.smul tendsto_const_nhds)
  apply ht.congr
  filter_upwards [he] with a ha
  apply ContinuousLinearMap.ext
  intro u
  apply (C.sobolevInclusion_dense P (k+2)).induction_on
    (p := fun v => (∑ i ∈ s, w i a • C.differentialSobolev P (T i) k) v =
      C.differentialSobolev P (Q a) k v) u
  · exact isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)
  intro f
  rw [C.differentialSobolev_inclusion, ha, map_sum, sum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [smul_apply, C.differentialSobolev_inclusion, map_smul]

omit [∀ x, Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    [T2Space X] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ X] [CompactSpace X] in
/-- A change in terms of order at most one preserves ellipticity.
Only equality of the second-order coefficients on the charts is needed. -/
theorem AnnsElliptic.elliptic_of_fixed_principal (h₀ : C.IsElliptic (Q 0))
    (ht : ∀ᶠ a in 𝓝 0, ∀ j y, y ∈ (C.chart j).target →
      ∀ z : SmoothPartials.MultiIndex n 2,
        (Q a).coefficients j ⟨Fin.last 2,z⟩ y = (Q 0).coefficients j ⟨Fin.last 2,z⟩ y) :
    ∀ᶠ a in 𝓝 0, C.IsElliptic (Q a) := by
  filter_upwards [ht] with a ha
  intro x ξ hξ
  have hsym : C.realPrincipalSymbol (Q a) x ξ = C.realPrincipalSymbol (Q 0) x ξ := by
    let j := (C.covers x).choose
    have hy : C.chart j x ∈ (C.chart j).target := (C.chart j).map_source (C.covers x).choose_spec
    have he (ζ : Fin n → ℂ) :
        CoordinatePDE.symbol ((Q a).coefficients j) (C.chart j x) ζ =
        CoordinatePDE.symbol ((Q 0).coefficients j) (C.chart j x) ζ := by
      unfold CoordinatePDE.symbol CoordinatePDE.symbolMatrix
      simp only [ha j _ hy]
    unfold realPrincipalSymbol principalSymbol coordinateSymbol
    dsimp only [j] at he
    rw [he]
  rw [hsym]
  exact h₀ x ξ hξ

/-- A family of elliptic differential operators on the same compact
bundle supplies all kernel, index and parameter regularity fields.
The partition realizing the Sobolev completions remains fixed. -/
def EllipticFamily.ofANNS
    (classOf : LinearMap.ker (D 0).δ →ₗ[ℂ] W)
    (exactness : Function.Exact (D 0).toCycles classOf)
    (twist : ∀ σ : E, ∃ b : V →ₗ⋆[ℂ] C.compatible, ∀ᶠ a in 𝓝 0, (D a).d σ = (D 0).d σ - b a)
    (adjoint : Continuous (D 0).dStar)
    (T : V →ₗ[ℂ] C.compatible →ₗ[ℂ] E) (bounded : ∀ a, Continuous (T a))
    (variation : ∀ᶠ a in 𝓝 0, (D a).dStar = (D 0).dStar - T a) :
    EllipticFamily V E W where
  F := C.compatible
  Z := Z
  C := D
  classOf := classOf
  exactness := exactness
  S := ℕ
  dom k := C.SobolevSpace P (k+2)
  tgt k := C.SobolevSpace P k
  M := AnnsElliptic.model C P D Q hQ hcont
  inducing := AnnsElliptic.inducing C P
  kernel := AnnsElliptic.kernel C P (Q 0) (by decide) hell.self_of_nhds
  index k := AnnsElliptic.index C P (Q 0) (by decide) hell.self_of_nhds k g ρ hg hρ
    (AnnsElliptic.symmetry C P D Q hQ g ρ pair)
  order := 0
  regular := AnnsElliptic.regular C P D Q hQ hcont hell 0
  twist := twist
  adjoint := adjoint
  T := T
  bounded := bounded
  variation := variation

end
end KT3

#print axioms KT3.DolbeaultComplex.laplacian_symmetric
#print axioms KT3.AnnsElliptic.kernel
#print axioms KT3.AnnsElliptic.index
#print axioms KT3.AnnsElliptic.model
#print axioms KT3.AnnsElliptic.regular
#print axioms KT3.AnnsElliptic.symmetry
#print axioms KT3.AnnsElliptic.continuous_of_expansion
#print axioms KT3.AnnsElliptic.elliptic_of_fixed_principal
#print axioms KT3.EllipticFamily.ofANNS
