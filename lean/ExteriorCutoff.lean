import FixedTube
import ANNS.ChapterI.BundleCompactTestEquiv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Extending a form from an open set containing the closed exterior

Smoothness of the section is only imposed on U. This lets its values on
the divisor be arbitrary. The cutoff equals one on a neighbourhood of Ω,
so that the exterior derivative is preserved at every point of Ω.
-/
namespace KT3.SerreTube
open Filter Topology TopologicalSpace Bundle
open ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
open scoped ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5000

attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
    (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (K : CompactExhaustion M) {p : ℕ}

theorem cutoff_extension {Ω U : Set M} (hΩ : IsClosed Ω) (ho : IsOpen U) (hs : Ω ⊆ U)
    (ζ : Section (E := E) (M := M) p)
    (hζ : ∀ j y, y ∈ (C.chart j).target → (C.chart j).symm y ∈ U →
      ContDiffAt ℝ ∞ (coordinate (C.chart j) ζ) y) :
    ∃ s : TubeTest C K p, ∀ j y, y ∈ (C.chart j).target → (C.chart j).symm y ∈ Ω →
      coordinate (C.chart j) (scalarForm C s.val) =ᶠ[𝓝 y] coordinate (C.chart j) ζ := by
  obtain ⟨L,hL,hΩL,hLU⟩ := exists_compact_between hΩ.isCompact ho hs
  obtain ⟨a,h1,h0,_⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ,E) hΩ hΩL (n := ⊤)
  let η : Section (E := E) (M := M) p := fun x => a x • ζ x
  have he (j : C.Index) (y : E) : coordinate (C.chart j) η y =
      a ((C.chart j).symm y) • coordinate (C.chart j) ζ y := rfl
  have hη (j : C.Index) : ContDiffOn ℝ ∞ (coordinate (C.chart j) η) (C.chart j).target := by
    intro y hy
    apply ContDiffAt.contDiffWithinAt
    by_cases hx : (C.chart j).symm y ∈ U
    · have ha : ContDiffOn ℝ ∞ (a ∘ (C.chart j).symm) (C.chart j).target :=
        contMDiffOn_iff_contDiffOn.mp (a.contMDiff.comp_contMDiffOn
          (contMDiffOn_symm_of_mem_maximalAtlas (C.modelCover.chart_smooth j)))
      rw [funext (he j)]
      exact (ha.contDiffAt ((C.chart j).open_target.mem_nhds hy)).smul (hζ j y hy hx)
    · have hn : (C.chart j).symm y ∈ Lᶜ := fun h => hx (hLU h)
      have hc := (C.chart j).continuousAt_symm hy
      refine (contDiffAt_const (c := (0 : E [⋀^Fin p]→L[ℝ] ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hc.eventually (hL.isClosed.isOpen_compl.eventually_mem hn)] with z hz
      rw [he, h0 _ hz]
      ext v
      rw [ContinuousAlternatingMap.smul_apply, zero_smul]
      rfl
  let s := ((C.formCover (Fin p)).testSpaceOnCompactEquiv K).symm (ofScalarSection C η hη)
  have hh : scalarForm C s.val = η := scalarForm_ofScalarSection C η hη
  refine ⟨s, ?_⟩
  intro j y hy hx
  rw [hh]
  have ha : ∀ᶠ x in 𝓝 ((C.chart j).symm y), a x = 1 :=
    h1.filter_mono (nhds_le_nhdsSet hx)
  filter_upwards [((C.chart j).continuousAt_symm hy).eventually ha] with z hz
  rw [he, hz, one_smul]

end
end KT3.SerreTube

#print axioms KT3.SerreTube.cutoff_extension
