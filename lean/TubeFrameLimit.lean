import TubeFrame
import DeformedSequence
import FrameMatch

/-!
# Convergence of parallel frames on compact supports

Use the same a and b and the same direction subsequence as in (4.14).
The two potentials depend real-linearly on these parameters. One
unimodular phase is matched between charts by the connected-cover argument.
-/
namespace KT3
open Filter Topology Set Step2Flat
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {X G : Type} [TopologicalSpace X] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {K : Set X}

/-- Linear dependence on a finite dimensional parameter makes convergence
uniform on a compact set where every coefficient is continuous. -/
theorem potential_limit (P : G →ₗ[ℝ] X → ℂ) (hc : IsCompact K)
    (hp : ∀ g, ContinuousOn (P g) K) {g : ℕ → G} (hg : Tendsto g atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n x => P (g n) x) (fun _ => 0) atTop K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let L : G →ₗ[ℝ] C(K, ℂ) :=
    { toFun := fun a => ⟨K.domRestrict (P a), continuousOn_iff_continuous_domRestrict.mp (hp a)⟩
      map_add' := by
        intro a b
        ext x
        change P (a+b) x.val = P a x.val + P b x.val
        rw [map_add]
        rfl
      map_smul' := by
        intro a b
        ext x
        change P (a • b) x.val = a • P b x.val
        rw [map_smul]
        rfl }
  have ht := (L.continuous_of_finiteDimensional.tendsto _).comp hg
  rw [map_zero] at ht
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn
  intro x hx
  exact (dist_comm _ _).trans_lt ((ContinuousMap.dist_lt_iff hε).mp hn ⟨x,hx⟩)

/-- One point of each mixed overlap suffices to match the constants. -/
theorem phase_potential_limit (P : G →ₗ[ℝ] X → ℂ) (hc : IsCompact K)
    (hp : ∀ g, ContinuousOn (P g) K) {g : ℕ → G} (hg : Tendsto g atTop (𝓝 0))
    {c : ℕ → ℂ} (hc' : Tendsto c atTop (𝓝 1)) :
    TendstoUniformlyOn (fun n x => c n * Complex.exp (-skew (P (g n)) x))
      (fun _ => 1) atTop K := by
  let f (z : ℂ × ℂ) := z.1 * Complex.exp (-(conj z.2 - z.2))
  have hf : ContinuousAt f (1,0) := by unfold f; fun_prop
  have h0 : f (1,0) = 1 := by simp [f]
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hf ε hε
  filter_upwards [Metric.tendsto_nhds.mp hc' δ hδ,
    Metric.tendstoUniformlyOn_iff.mp (potential_limit P hc hp hg) δ hδ] with n hn hu
  intro x hx
  have h : dist (c n,P (g n) x) (1, (0 : ℂ)) < δ :=
    Prod.dist_eq.trans_lt (max_lt_iff.mpr ⟨hn,(dist_comm _ _).trans_lt (hu x hx)⟩)
  have h' := hd h
  rw [h0, dist_comm] at h'
  exact h'

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : Submodule ℂ H} {η : ℕ → H} (L : OrthogonalLimit A η)
  {U : Set E} {α β : ℕ → E → Form E 1}

/-- Compact evaluation of one coefficient in the charts of TubeFrame.
The two maps are local primitives of b after projection and of ã,
respectively, restricted to the indicated compact set. -/
structure FrameEvaluation (L : OrthogonalLimit A η) (X : Type) [TopologicalSpace X]
    (U : Set E) (α β : ℕ → E → Form E 1) (S : Set X) where
  T : ∀ n, TubeFrame U (α n) (β n)
  x : X → E
  K : Set X
  compact : IsCompact K
  inside : S ⊆ K
  P : H →ₗ[ℝ] X → ℂ
  Q : A →ₗ[ℝ] X → ℂ
  continuousP : ∀ h, ContinuousOn (P h) K
  continuousQ : ∀ a, ContinuousOn (Q a) K
  u : ∀ᶠ n in atTop, ∀ y ∈ S, (T n).u ((T n).π (x y)) = P (L.b (L.φ n)) y
  v : ∀ᶠ n in atTop, ∀ y ∈ S, (T n).v (x y) = Q (L.parameter n) y
  phase : Tendsto (fun n => (T n).c) atTop (𝓝 1)

namespace FrameEvaluation
variable {L} {S : Set X} (F : FrameEvaluation L X U α β S)

def frame (n : ℕ) (y : X) := (F.T n).ε (F.x y)

theorem limit : TendstoUniformlyOn F.frame (fun _ => 1) atTop S := by
  let R : H × A →ₗ[ℝ] X → ℂ :=
    F.P.comp (LinearMap.fst ℝ H A) + F.Q.comp (LinearMap.snd ℝ H A)
  have hR (z : H × A) : ContinuousOn (R z) F.K :=
    (F.continuousP z.1).add (F.continuousQ z.2)
  have h := phase_potential_limit R F.compact hR
    ((L.b_zero.comp L.strict.tendsto_atTop).prodMk_nhds L.parameter_limit) F.phase
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h ε hε,F.u,F.v] with n hn hu hv
  intro y hy
  have he : F.frame n y = (F.T n).c *
      Complex.exp (-skew (R (L.b (L.φ n), L.parameter n)) y) := by
    simp only [frame, TubeFrame.ε, TubeFrame.logFrame, skew, hu y hy, hv y hy]
    change _ = (F.T n).c * Complex.exp (-(conj (F.P (L.b (L.φ n)) y + F.Q (L.parameter n) y) -
      (F.P (L.b (L.φ n)) y + F.Q (L.parameter n) y)))
    rw [map_add]
    congr 3
    abel
  rw [he]
  exact hn y (F.inside hy)

end FrameEvaluation

def Step2Weight.of_parallel {c : ℂ} (weight : C(X,ℂ)) (localValue : ℕ → X → ℂ)
    (F : FrameEvaluation L X U α β (Function.support weight))
    (product : ℕ → C(X,ℂ))
    (formula : ∀ᶠ n in atTop, ∀ y, product n y = weight y * (localValue n y * F.frame n y))
    (localLimit : TendstoUniformlyOn localValue (fun _ => c) atTop (Function.support weight)) :
    Step2Weight X c :=
  ⟨weight, localValue, F.frame, product, formula, localLimit, F.limit⟩

end
end KT3
#print axioms KT3.potential_limit
#print axioms KT3.phase_potential_limit
#print axioms KT3.FrameEvaluation.limit
#print axioms KT3.Step2Weight.of_parallel
