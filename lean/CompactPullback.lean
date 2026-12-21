module

public import ANNS.ChapterI.ManifoldExteriorPullbackSmooth
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! # Uniform convergence of pullbacks on compact parameter sets

At each point of the set of integration, use one coordinate chart and a
neighbourhood on which the scalar forms converge uniformly over that set.
No derivatives of the varying forms are needed.
-/

@[expose] public section
noncomputable section
open Filter Topology Bundle Set
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace ANNS.ManifoldFormMaps
open ManifoldExteriorDerivative

theorem uniform_bounded_apply {X A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {S : Set X} {f : ℕ → X → A} {g : X → A}
    (h : TendstoUniformlyOn f g atTop S) (L : X → A →L[ℝ] B)
    {M : ℝ} (hM : 0 < M) (hb : ∀ x ∈ S, ‖L x‖ ≤ M) :
    TendstoUniformlyOn (fun i x => L x (f i x)) (fun x => L x (g x)) atTop S := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ (div_pos hε hM)] with i hi
  intro x hx
  rw [dist_eq_norm,← map_sub]
  refine ((L x).le_of_opNorm_le (hb x hx) _).trans_lt ?_
  rw [mul_comm]
  exact (lt_div_iff₀ hM).mp (by rw [← dist_eq_norm]; exact hi x hx)

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ,E) ∞ X] {p : ℕ}

/-- Uniform convergence in local coordinates relative to the set Z. -/
def OnCompact
    (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial X (Fin 1 → ℂ)))
    (Z : Set X) (f : ℕ → Section (E := E) (M := X) p) (g : Section (E := E) (M := X) p) :
    Prop :=
  ∀ x ∈ Z, ∃ j : C.Index, x ∈ (C.chart j).source ∧ ∃ K ∈ 𝓝 (C.chart j x),
    TendstoUniformlyOn (fun i => coordinate (C.chart j) (f i))
      (coordinate (C.chart j) g) atTop (K ∩ (C.chart j).symm ⁻¹' Z)

variable {C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial X (Fin 1 → ℂ))}
    {Z : Set X} {f : ℕ → Section (E := E) (M := X) p} {g : Section (E := E) (M := X) p}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem OnCompact.pullback (h : OnCompact C Z f g) (τ : V → X) {U K : Set V}
    (ho : IsOpen U) (hτ : ContMDiffOn 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ τ U)
    (hK : IsCompact K) (hs : K ⊆ U) (hm : MapsTo τ K Z) :
    TendstoUniformlyOn (fun i => ManifoldExteriorDerivative.pullback τ (f i))
      (ManifoldExteriorDerivative.pullback τ g) atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  intro u hu x hx
  obtain ⟨j,hj,S,hS,hf⟩ := h (τ x) (hm hx)
  let c := C.chart j
  have hc := C.modelCover.chart_smooth j
  have ht := hτ.contMDiffAt (ho.mem_nhds (hs hx))
  have ha := chart_comp_smoothAt c hc τ hj ht
  let L : V → (E [⋀^Fin p]→L[ℝ] ℂ) →L[ℝ] (V [⋀^Fin p]→L[ℝ] ℂ) :=
    fun y => ContinuousAlternatingMap.compContinuousLinearMapCLM (fderiv ℝ (c ∘ τ) y)
  have hL : ContinuousAt L x :=
    (FormPullback.compContinuousLinearMap_smooth (E := E) (E' := V)
      (F := ℂ) (p := p)).continuous.continuousAt.comp (ha.continuousAt_fderiv (by simp))
  have hLn := hL.preimage_mem_nhds (Metric.ball_mem_nhds (L x) one_pos)
  let M := ‖L x‖ + 1
  have hM : ‖L x‖ < M := lt_add_one _
  let D := K ∩ U ∩ τ ⁻¹' c.source ∩ (c ∘ τ) ⁻¹' S ∩ {y | ‖L y‖ < M}
  have hD : D ∈ 𝓝[K] x := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (hs hx)),
      mem_nhdsWithin_of_mem_nhds (ht.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hj)),
      mem_nhdsWithin_of_mem_nhds (ha.continuousAt.preimage_mem_nhds hS),
      mem_nhdsWithin_of_mem_nhds (hLn)]
      with y hy hyu hys hyS hb
    refine ⟨⟨⟨⟨hy,hyu⟩,hys⟩,hyS⟩,?_⟩
    change ‖L y‖ < M
    have h1 : dist (L y) (L x) < 1 := hb
    exact sub_lt_iff_lt_add'.mp ((norm_sub_norm_le (L y) (L x)).trans_lt (by rw [← dist_eq_norm]; exact h1))

  have hd (y : V) (hy : y ∈ D) : c (τ y) ∈ S ∩ c.symm ⁻¹' Z := by
    refine ⟨hy.1.2,?_⟩
    rw [mem_preimage,c.left_inv (show τ y ∈ c.source from hy.1.1.2)]
    exact hm hy.1.1.1.1
  have hf' : TendstoUniformlyOn (fun i y => coordinate c (f i) (c (τ y)))
      (fun y => coordinate c g (c (τ y))) atTop D := by
    intro v hv
    filter_upwards [hf v hv] with i hi y hy
    exact hi _ (hd y hy)
  have hl := uniform_bounded_apply hf' L ((norm_nonneg (L x)).trans_lt hM)
    (fun _ hy => le_of_lt hy.2)
  refine ⟨D,hD,?_⟩
  filter_upwards [hl u hu] with i hi y hy
  have hdy := (hτ.mdifferentiableOn (by simp)).mdifferentiableAt (ho.mem_nhds hy.1.1.1.2)
  have hc' : τ y ∈ c.source := hy.1.1.2
  rw [pullback_chart c hc τ g hc' hdy,pullback_chart c hc τ (f i) hc' hdy]
  exact hi _ hy

end ANNS.ManifoldFormMaps
#print axioms ANNS.ManifoldFormMaps.uniform_bounded_apply
#print axioms ANNS.ManifoldFormMaps.OnCompact.pullback
