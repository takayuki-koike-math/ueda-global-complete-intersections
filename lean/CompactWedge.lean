import CompactPullback
import TubeCoordinates

/-! # Local uniform convergence is preserved by a fixed connection term -/
open Filter Topology TopologicalSpace Bundle Set
open ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
open scoped ContDiff Manifold
open KT3 KT3.Step2Flat
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096
attribute [local instance] KT3.testGroup KT3.testComplex KT3.testReal KT3.testFiber KT3.tangentFinite

namespace ANNS.ManifoldFormMaps
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]
    {C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ))}
    {K : CompactExhaustion M} {p : ℕ} {Z : Set M}

theorem OnCompact.wedgeOne {u : ℕ → TubeTest C K p} {v : TubeTest C K p}
    (h : OnCompact C Z (fun i => scalarForm C (u i).val) (scalarForm C v.val))
    (α : Section (E := E) (M := M) 1)
    (hα : ∀ j, ContDiffOn ℝ ∞ (coordinate (C.chart j) α) (C.chart j).target) :
    OnCompact C Z (fun i => scalarForm C (KT3.wedgeOne C K α hα (u i)).val)
      (scalarForm C (KT3.wedgeOne C K α hα v).val) := by
  intro x hx
  obtain ⟨j,hj,S,hS,hf⟩ := h x hx
  let c := C.chart j
  let L : E → Form E p →L[ℝ] Form E (p+1) := fun y => left (coordinate c α y)
  have ha := (hα j).continuousOn.continuousAt (c.open_target.mem_nhds (c.map_source hj))
  have hL : ContinuousAt L (c x) :=
    (continuousAt_const (y := (-1 : ℝ)^p)).smul ((ScalarExteriorProduct.wedgeRealCLM (p := p) (q := 1)
      (E := E)).flip.continuous.continuousAt.comp ha)
  have hn : ContinuousAt (fun y => ‖L y‖) (c x) := ContinuousAt.norm (f := L) hL
  let B := ‖L (c x)‖ + 1
  have hb : ‖L (c x)‖ < B := lt_add_one _
  let D := S ∩ {y | ‖L y‖ < B}
  have hD : D ∈ 𝓝 (c x) := inter_mem hS (hn.preimage_mem_nhds (gt_mem_nhds hb))
  refine ⟨j,hj,D,hD,?_⟩
  have hm : D ∩ c.symm ⁻¹' Z ⊆ S ∩ c.symm ⁻¹' Z := fun _ hy => ⟨hy.1.1,hy.2⟩
  have hw := uniform_bounded_apply (hf.mono hm) L
    ((norm_nonneg (L (c x))).trans_lt hb) (fun _ hy => le_of_lt hy.1.2)
  have he (a : TubeTest C K p) :
      coordinate (C.chart j) (scalarForm C (KT3.wedgeOne C K α hα a).val) =
        fun y => L y (coordinate (C.chart j) (scalarForm C a.val) y) :=
    funext (coordinate_wedgeOne C K a α hα j)
  rw [show (fun i => coordinate (C.chart j) (scalarForm C (KT3.wedgeOne C K α hα (u i)).val)) =
      fun i y => L y (coordinate (C.chart j) (scalarForm C (u i).val) y) from
        funext (fun i => he (u i)),he v]
  exact hw

end ANNS.ManifoldFormMaps

#print axioms ANNS.ManifoldFormMaps.OnCompact.wedgeOne
