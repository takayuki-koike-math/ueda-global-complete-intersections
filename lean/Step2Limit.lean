import QuotientDisc
import GreenCorrection
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Proposition 4.1, Step 2. Uniform convergence and passage to integrals

Compact spaces X and Y index the boundary and interior coefficients.
They can include finitely many chart and component labels, so the
complex functions below model vector-valued forms in coordinates.
Each summand is already multiplied by its partition factor. The local
pole terms and frame coefficients need estimates only on its support.
-/
namespace KT3
open Filter
open scoped Topology
noncomputable section

/-- The scalar weight is χ on the boundary and a component of dχ in
the interior. The local function is q or the regularized difference r.
Only the product must be a global continuous coefficient. -/
structure Step2Weight (X : Type*) [TopologicalSpace X] (c : ℂ) where
  weight : C(X,ℂ)
  localValue : ℕ → X → ℂ
  frame : ℕ → X → ℂ
  product : ℕ → C(X,ℂ)
  formula : ∀ᶠ n in atTop, ∀ x, product n x = weight x * (localValue n x * frame n x)
  localLimit : TendstoUniformlyOn localValue (fun _ => c) atTop (Function.support weight)
  frameLimit : TendstoUniformlyOn frame (fun _ => 1) atTop (Function.support weight)

namespace Step2Weight
variable {X : Type*} [TopologicalSpace X] {c : ℂ} (P : Step2Weight X c)

/-- The coordinate of a point may vary over all the transverse discs.
The difference quotient is evaluated even at the divisor. -/
theorem localLimit_of_disc {I : Type*} {R : ℝ} {qj qk τ r : ℕ → I → ℂ → ℂ}
    (hR : 0 < R)
    (ha : ∀ i x, AnalyticOnNhd ℂ (r i x) (Metric.closedBall 0 R))
    (he : ∀ i x w, ‖w‖ = R → r i x w = (τ i x w * qk i x w - qj i x w) / w)
    (hj : Laurent.OuterOne atTop R qj) (hk : Laurent.OuterOne atTop R qk)
    (ht : Laurent.OuterOne atTop R τ)
    (χ : C(X,ℂ)) (b : X → I) (w : X → ℂ)
    (hw : ∀ x ∈ Function.support χ, ‖w x‖ ≤ R) :
    TendstoUniformlyOn (fun n x => r n (b x) (w x)) (fun _ => 0) atTop
      (Function.support χ) := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [Laurent.quotient_disc_limit hR ha he hj hk ht ε hε] with n hn
  intro x hx
  rw [dist_zero_left]
  exact hn (b x) (w x) (hw x hx)

variable [CompactSpace X]

theorem product_limit :
    Tendsto P.product atTop (𝓝 (P.weight * ContinuousMap.const X c)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hm : ContinuousAt (fun z : ℂ × ℂ => z.1 * z.2) (c,1) := by fun_prop
  have hp : 0 < ‖P.weight‖ + 1 := by positivity
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp hm (ε / (‖P.weight‖ + 1))
    (div_pos hε hp)
  filter_upwards [P.formula, Metric.tendstoUniformlyOn_iff.mp P.localLimit δ hδ,
    Metric.tendstoUniformlyOn_iff.mp P.frameLimit δ hδ] with n hn hl hf
  apply (ContinuousMap.dist_lt_iff hε).mpr
  intro x
  rw [hn, ContinuousMap.mul_apply, ContinuousMap.const_apply]
  by_cases hx : P.weight x = 0
  · simpa [hx]
  have hdist : dist (P.localValue n x, P.frame n x) (c, (1 : ℂ)) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_comm _ _).trans_lt (hl x hx), (dist_comm _ _).trans_lt (hf x hx)⟩
  have he : ‖P.localValue n x * P.frame n x - c‖ < ε / (‖P.weight‖ + 1) := by
    simpa only [mul_one, dist_eq_norm] using hclose hdist
  have hb : ‖P.weight x‖ ≤ ‖P.weight‖ + 1 :=
    ((P.weight.norm_le (norm_nonneg _)).mp le_rfl x).trans (le_add_of_nonneg_right zero_le_one)
  rw [dist_eq_norm, ← mul_sub, norm_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_lt ((lt_div_iff₀ hp).mp he)

theorem boundary_limit (B : Step2Weight X 1) : Tendsto B.product atTop (𝓝 B.weight) := by
  have h : ContinuousMap.const X (1 : ℂ) = 1 := rfl
  simpa only [h, mul_one] using B.product_limit

theorem bulk_limit (B : Step2Weight X 0) : Tendsto B.product atTop (𝓝 0) := by
  have h : ContinuousMap.const X (0 : ℂ) = 0 := rfl
  simpa only [h, mul_zero] using B.product_limit
end Step2Weight

/-- Apply a continuous coordinate extraction to the convergence of
the smooth representatives from Step 1 along a sequence of parameters.
On the boundary this can include division by the nonvanishing coordinate,
whereas in the interior it is applied to the regular numerator. -/
theorem step2_smooth_factor {A F X : Type*} [TopologicalSpace A] [Zero A]
    [TopologicalSpace F] [TopologicalSpace X] [CompactSpace X]
    {σ : A → F} {σ₀ : F} (hσ : Tendsto σ (𝓝 0) (𝓝 σ₀))
    {a : ℕ → A} (ha : Tendsto a atTop (𝓝 0))
    (coeff : F → C(X,ℂ)) (hc : ContinuousAt coeff σ₀) :
    Tendsto (fun n => coeff (σ (a n))) atTop (𝓝 (coeff σ₀)) :=
  hc.tendsto.comp (hσ.comp ha)

/-- Apply Step 1 once and extract both smooth factors from the *same*
family of representatives. The Green existence input can be supplied
by `DolbeaultComplex.local_green_of_sobolev`. -/
theorem step2_deformed_factors
    {A E F Z W X Y K : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [FiniteDimensional ℂ A] [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul ℂ F]
    [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
    (D : A → DolbeaultComplex E F Z) (classOf : LinearMap.ker (D 0).δ →ₗ[ℂ] W)
    (he : Function.Exact (D 0).toCycles classOf) (hw : Subsingleton W)
    (hPDE : DolbeaultComplex.LocalGreenExistence D)
    (σ₀ : E) (hσ : (D 0).d σ₀ = 0) (B : A →ₗ⋆[ℂ] F)
    (twist : ∀ᶠ a in 𝓝 0, (D a).d σ₀ = (D 0).d σ₀ - B a)
    (hstar : ContinuousAt (fun p : A × F => (D p.1).dStar p.2) (0,0))
    {a : ℕ → A} (ha : Tendsto a atTop (𝓝 0))
    (ξ : E → C(X,ℂ)) (α : K → E → C(Y,ℂ))
    (hξ : ContinuousAt ξ σ₀) (hα : ∀ k, ContinuousAt (α k) σ₀) :
    ∃ u : ℕ → E, (∀ᶠ n in atTop, (D (a n)).d (u n) = 0) ∧
      Tendsto u atTop (𝓝 σ₀) ∧ Tendsto (ξ ∘ u) atTop (𝓝 (ξ σ₀)) ∧
      ∀ k, Tendsto (α k ∘ u) atTop (𝓝 (α k σ₀)) := by
  obtain ⟨σ,_,hclosed,hlim⟩ :=
    DolbeaultComplex.deformation_twisted D classOf he hw hPDE σ₀ hσ B twist hstar
  exact ⟨σ ∘ a, ha.eventually hclosed, hlim.comp ha,
    step2_smooth_factor hlim ha ξ hξ, fun k => step2_smooth_factor hlim ha (α k) (hα k)⟩

/-- At a fixed tube radius, A and B are specified through their
coordinate formulas. The integrals include the fixed pulled-back wedge
factor and are real-linear in the first input. -/
structure Step2Data (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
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
  ξ : ℕ → C(X,ℂ)
  ξ₀ : C(X,ℂ)
  α : K → ℕ → C(Y,ℂ)
  α₀ : K → C(Y,ℂ)
  smoothBoundary : Tendsto ξ atTop (𝓝 ξ₀)
  smoothBulk : ∀ k ∈ t, Tendsto (α k) atTop (𝓝 (α₀ k))
  I : H →L[ℝ] C(X,ℂ) →L[ℝ] ℂ
  L : H →L[ℝ] C(Y,ℂ) →L[ℝ] ℂ
  boundaryEq : ∀ᶠ n in atTop, ∀ v,
    boundary n v = I v ((∑ j ∈ s, (bd j).product n) * ξ n)
  bulkEq : ∀ᶠ n in atTop, ∀ v, bulk n v = L v (∑ k ∈ t, (inside k).product n * α k n)
  finalEq : ∀ v, final v = I v ξ₀

attribute [instance] Step2Data.tx Step2Data.ty Step2Data.cx Step2Data.cy

namespace Step2Data
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {boundary bulk : ℕ → H → ℂ} {final : H → ℂ}
  (D : Step2Data H boundary bulk final)

def A (n : ℕ) : C(D.X,ℂ) := (∑ j ∈ D.s, (D.bd j).product n) * D.ξ n

def B (n : ℕ) : C(D.Y,ℂ) := ∑ k ∈ D.t, (D.inside k).product n * D.α k n

/-- The boundary form tends to Ξ₀ in the uniform norm. -/
theorem limitA : Tendsto D.A atTop (𝓝 D.ξ₀) := by
  have hp := tendsto_finsetSum (f := fun j => (D.bd j).product)
    (a := fun j => (D.bd j).weight) D.s (fun j _ => (D.bd j).boundary_limit)
  rw [D.partition] at hp
  unfold A
  simpa only [one_mul] using (hp.mul D.smoothBoundary)

/-- The regularized interior form tends uniformly to zero. -/
theorem limitB : Tendsto D.B atTop (𝓝 0) := by
  have hp := tendsto_finsetSum
    (f := fun k n => (D.inside k).product n * D.α k n)
    (a := fun k => 0 * D.α₀ k) D.t (fun k hk =>
      (D.inside k).bulk_limit.mul (D.smoothBulk k hk))
  unfold B
  simpa only [zero_mul, Finset.sum_const_zero] using hp

include D in
theorem moving_limits {u : ℕ → H} {v : H} (hv : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => boundary n (u n)) atTop (𝓝 (final v)) ∧
    Tendsto (fun n => bulk n (u n)) atTop (𝓝 0) := by
  have hi : Continuous (fun z : H × C(D.X,ℂ) => D.I z.1 z.2) :=
    (D.I.continuous.comp continuous_fst).clm_apply continuous_snd
  have hl : Continuous (fun z : H × C(D.Y,ℂ) => D.L z.1 z.2) :=
    (D.L.continuous.comp continuous_fst).clm_apply continuous_snd
  constructor
  · rw [D.finalEq v]
    apply ((hi.tendsto (v,D.ξ₀)).comp (hv.prodMk_nhds D.limitA)).congr'
    exact D.boundaryEq.mono fun n hn => (hn (u n)).symm
  · have hb := (hl.tendsto (v,0)).comp (hv.prodMk_nhds D.limitB)
    rw [map_zero] at hb
    exact hb.congr' (D.bulkEq.mono fun n hn => (hn (u n)).symm)

include D in
theorem limits :
    (∀ v, Tendsto (fun n => boundary n v) atTop (𝓝 (final v))) ∧
    (∀ v, Tendsto (fun n => bulk n v) atTop (𝓝 0)) :=
  ⟨fun v => (D.moving_limits (tendsto_const_nhds (x := v))).1,
    fun v => (D.moving_limits (tendsto_const_nhds (x := v))).2⟩
end Step2Data

end
end KT3

#print axioms KT3.Step2Weight.localLimit_of_disc
#print axioms KT3.Step2Weight.product_limit
#print axioms KT3.Step2Weight.boundary_limit
#print axioms KT3.Step2Weight.bulk_limit
#print axioms KT3.step2_smooth_factor
#print axioms KT3.step2_deformed_factors
#print axioms KT3.Step2Data.limitA
#print axioms KT3.Step2Data.limitB
#print axioms KT3.Step2Data.moving_limits
#print axioms KT3.Step2Data.limits
