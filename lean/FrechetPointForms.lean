import ANNS.ChapterI.FrechetClosedGraph
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-! # Compact convergence of alternating forms from scalar point evaluations

No smooth structure is needed on the parameter set of evaluation points.
For linear maps out of a Fréchet space, pointwise scalar continuity and
continuity of each individual field suffice by the closed graph theorem. -/
noncomputable section
namespace ANNS.FrechetClosedGraph
open Filter Topology Set
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000

variable {E W X : Type} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [CompleteSpace E] [FirstCountableTopology E] [T2Space E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace X]
    {p : ℕ} {K : Set X}

theorem uniform_tests {R I : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]
    (test : I → R →L[ℝ] ℂ) (separate : ∀ a b : R, (∀ i, test i a = test i b) → a = b)
    (F : E → X → R)
    (hK : IsCompact K)
    (hf : ∀ u, ContinuousOn (F u) K)
    (ha : ∀ u v x, x ∈ K → F (u + v) x = F u x + F v x)
    (hm : ∀ (b : ℝ) u x, x ∈ K → F (b • u) x = b • F u x)
    (hc : ∀ x ∈ K, ∀ v, Continuous (fun u => test v (F u x)))
    {ι : Type} {l : Filter ι} {u : ι → E} {u₀ : E} (hu : Tendsto u l (𝓝 u₀)) :
    TendstoUniformlyOn (fun n => F (u n)) (F u₀) l K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let G : E →ₗ[ℝ] C(K,R) :=
    { toFun := fun u => ⟨K.domRestrict (F u), (hf u).domRestrict⟩
      map_add' := by
        intro u v
        exact ContinuousMap.ext fun x => ha u v x x.property
      map_smul' := by
        intro b u
        exact ContinuousMap.ext fun x => hm b u x x.property }
  have hg : (G.graph : Set (E × C(K,R))) =
      {z | ∀ (x : K) (v : I), test v (z.2 x) = test v (F z.1 x)} := by
    ext z
    change z.2 = G z.1 ↔ _
    exact ⟨fun h x v => by rw [h]; rfl,
      fun h => ContinuousMap.ext fun x => separate _ _ (h x)⟩
  have h : Continuous G := by
    refine continuous_of_graph_closed G ?_
    rw [hg]
    simp_rw [ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun v => isClosed_eq ?_ ?_
    · exact (test v).continuous.comp
        ((show Continuous (fun z : C(K,R) => z x) from continuous_eval_const x).comp continuous_snd)
    · exact (hc x x.property v).comp continuous_fst
  have ht : Tendsto (fun n => G (u n)) l (𝓝 (G u₀)) := (h.tendsto u₀).comp hu
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds (a := G u₀)).mp ht ε hε] with n hn
  intro x hx
  rw [dist_comm]
  exact (ContinuousMap.dist_lt_iff hε).mp hn ⟨x,hx⟩

theorem uniform_forms
    (F : E → X → W [⋀^Fin p]→L[ℝ] ℂ)
    (hK : IsCompact K)
    (hf : ∀ u, ContinuousOn (F u) K)
    (ha : ∀ u v x, x ∈ K → F (u + v) x = F u x + F v x)
    (hm : ∀ (b : ℝ) u x, x ∈ K → F (b • u) x = b • F u x)
    (hc : ∀ x ∈ K, ∀ v, Continuous (fun u => F u x v))
    {ι : Type} {l : Filter ι} {u : ι → E} {u₀ : E} (hu : Tendsto u l (𝓝 u₀)) :
    TendstoUniformlyOn (fun n => F (u n)) (F u₀) l K :=
  uniform_tests (I := Fin p → W) (ContinuousAlternatingMap.apply ℝ W ℂ) (fun _ _ => ContinuousAlternatingMap.ext)
    F hK hf ha hm hc hu

end ANNS.FrechetClosedGraph
#print axioms ANNS.FrechetClosedGraph.uniform_forms
