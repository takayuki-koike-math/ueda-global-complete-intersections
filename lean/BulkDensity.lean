import BulkMeasure

/-! # Integrating one density evaluated in patch-dependent frames -/

namespace KT3.SerreTube
open Filter Topology MeasureTheory TopologicalSpace Bundle Set
open ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
open BoxFormStokes
open scoped ContDiff Manifold ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6500
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

namespace Bulk
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {Ω : Set X}
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial X (Fin 1 → ℂ)))
    [T2Space X] [CompactSpace X] {ι : Type} (B : EmbeddedBoundary.Atlas E Ω n ι)
    (K : CompactExhaustion X) [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    (j : X → C.Index) (y : X → E) (v : X → Fin (n+1) → E)


/-- A patch may choose its own normalized frame. Only the evaluation of
the top form has to agree on the part of the patch inside the domain. -/
theorem current_density (f : TubeTest C K (n+1)) (density : X → ℂ)
    (frame : ι → X → Fin (n+1) → E)
    (transport : ∀ p, Transport C (B.patch p) μ j y (frame p))
    (eval : ∀ p x, x ∈ Ω → x ∈ (B.patch p).ambient →
      Face.eval C j y (frame p) f.val x = density x) :
    IntegrableOn density Ω μ ∧ B.current C K f = ∫ x in Ω, density x ∂μ := by
  classical
  let Q := B.partition ⟨univ,isCompact_univ⟩
  let g : Q.Index → X → ℂ := fun i x => Q.weight i x • density x
  have h (i : Q.Index) :
      IntegrableOn (g i) Ω μ ∧
        (B.patch (Q.chart i)).integral C (weight C (Q.weight i) f.val) = ∫ x in Ω, g i x ∂μ := by
    have e : (fun x => Q.weight i x • Face.eval C j y (frame (Q.chart i)) f.val x)
        =ᵐ[μ.restrict Ω] g i := by
      filter_upwards [ae_restrict_mem B.closed.measurableSet] with x hx
      by_cases h : Q.weight i x = 0
      · simp only [g,h,zero_smul]
      · rw [eval _ x hx (Q.subordinate i (subset_tsupport _ (show x ∈
          Function.support (Q.weight i) from h)))]
    have he := (transport (Q.chart i)).change (Q.weight i) f.val B.closed (Q.subordinate i)
    exact ⟨he.1.congr e,he.2.trans (integral_congr_ae e)⟩
  have hh : ∀ i ∈ (Finset.univ : Finset Q.Index), Integrable (g i) (μ.restrict Ω) :=
    fun i _ => (h i).1
  have he : density = fun x => ∑ i, g i x := by
    funext x
    simp only [g, ← Finset.sum_smul, Q.sum_eq_one _ (mem_univ _), one_smul]
  have hs : f.val ∈ (C.formCover (Fin (n+1))).supported univ :=
    fun x hx => (hx (mem_univ x)).elim
  rw [he,B.current_apply C K f ⟨univ,isCompact_univ⟩ Q hs,B.total_apply]
  exact ⟨integrable_finsetSum _ hh,
    (Finset.sum_congr rfl fun i _ => (h i).2).trans (integral_finsetSum _ hh).symm⟩

end Bulk
end
end KT3.SerreTube
#print axioms KT3.SerreTube.Bulk.current_density
