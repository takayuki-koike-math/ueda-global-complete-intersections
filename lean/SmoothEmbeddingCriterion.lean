module

public import ANNS.ChapterI.GreeneImmersion
public import Mathlib.Geometry.Manifold.SmoothEmbedding

/-! # Smooth embeddings from injectivity of the manifold derivative -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 7600

namespace ANNS.GreeneWu
open Module

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    {f : M → N}

theorem smooth_embedding_of_derivative (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f)
    (hi : IsEmbedding f) (hd : ∀ x, Injective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x)) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f := by
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := Extra E F) ?_,hi⟩
  intro x
  let c := chartAt E x
  let a := chartAt F (f x)
  have hx : x ∈ c.source := mem_chart_source _ _
  have ha : f x ∈ a.source := mem_chart_source _ _
  let φ : E → F := a ∘ f ∘ c.symm
  let U := c.target ∩ (f ∘ c.symm) ⁻¹' a.source
  have ho : IsOpen U := c.symm.isOpen_inter_preimage (a.open_source.preimage hf.continuous)
  have hxU : c x ∈ U := ⟨c.map_source hx,by
    change f (c.symm (c x)) ∈ a.source
    rwa [c.left_inv hx]⟩
  have hφ : ContDiffOn ℝ ∞ φ U := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact contMDiffOn_chart.comp
      (hf.comp_contMDiffOn (contMDiffOn_chart_symm.mono inter_subset_left)) (fun _ h => h.2)
  have hi' := hd x
  rw [mfderiv,ite_eq_left ((hf x).mdifferentiableAt (by simp)),modelWithCornersSelf_coe,
    range_id,fderivWithin_univ] at hi'
  have hv : Injective (fderiv ℝ φ (c x)) := hi'
  obtain ⟨e,he,heq,h₁,h₂⟩ := normal_coordinates ho hφ hxU hv
  let T : (E × Extra E F) ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by
    have h := LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℝ φ (c x)).toLinearMap) hv
    simp only [finrank_prod,Extra,finrank_pi,Fintype.card_fin]
    omega)
  let b := a.trans (e.symm.transHomeomorph T.toHomeomorph)
  have hb : b ∈ IsManifold.maximalAtlas 𝓘(ℝ,F) ∞ N := by
    apply b.mem_maximalAtlas_of_contMDiffOn
    · exact (T.contDiff.comp_contDiffOn h₂).contMDiffOn.comp
        (contMDiffOn_chart.mono (fun _ h => h.1)) (fun _ h => h.2)
    · exact contMDiffOn_chart_symm.comp
        ((h₁.comp (T.symm.contDiff.contDiffOn (s := b.target)) (fun _ h => h.1)).contMDiffOn) (fun _ h => h.2)
  let O := {z | (c z,(0 : Extra E F)) ∈ e.source} ∩ f ⁻¹' a.source
  let d := c.restr O
  have hd' : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M :=
    d.mem_maximalAtlas_of_contMDiffOn
      (contMDiffOn_chart.mono (fun _ hz ↦ hz.1))
      (contMDiffOn_chart_symm.mono (fun _ hz ↦ hz.1))
  have H (z : M) (hz : z ∈ d.source) :
      f z ∈ b.source ∧ b (f z) = T (d z,0) := by
    have hf' : e (c z,0) = a (f z) := (heq _).trans (congrArg (a ∘ f) (c.left_inv hz.1))
    obtain ⟨h₃,h₄⟩ := (show z ∈ O from interior_subset hz.2)
    refine ⟨⟨h₄,?_⟩,?_⟩
    · change a (f z) ∈ e.target
      rw [← hf']
      exact e.map_source h₃
    · change T (e.symm (a (f z))) = _
      rw [← hf',e.left_inv h₃]
      rfl
  have hdx : x ∈ d.source := ⟨hx,mem_interior_iff_mem_nhds.mpr
    (inter_mem ((c.continuousAt hx).prodMk (continuousAt_const (y := (0 : Extra E F))) |>.preimage_mem_nhds (e.open_source.mem_nhds he))
      (hf.continuous.continuousAt.preimage_mem_nhds (a.open_source.mem_nhds ha)))⟩
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts T d b hdx (H x hdx).1 hd' hb
    (fun z hz ↦ (H z hz).1) ?_
  intro z hz
  have hzt : z ∈ d.target := by simpa only [mfld_simps] using hz
  change b (f (d.symm z)) = T (z,0)
  rw [(H _ (d.map_target hzt)).2,d.right_inv hzt]

end ANNS.GreeneWu
#print axioms ANNS.GreeneWu.smooth_embedding_of_derivative
