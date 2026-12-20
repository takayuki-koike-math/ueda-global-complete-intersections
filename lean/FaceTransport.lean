import FaceDensityChange
import FaceAtlas

/-! # Signed transport from the derivative of the circle parametrization -/
namespace KT3.SerreTube.Face
open Filter Topology MeasureTheory TopologicalSpace Set
open ANNS ANNS.BoxFormStokes ANNS.EmbeddedBoundary
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open scoped ENNReal Manifold ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 610000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500

variable {Y : Type} [TopologicalSpace Y] {X E : Type}
    [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    {Ω : Set X} {d m n : ℕ} {P : Patch E Ω n} {Γ : Y × ℝ → X}
    {I : Set ℝ} {c : OpenPartialHomeomorph Y (H m)} {Φ : Space n ≃L[ℝ] H m × ℝ}
    {s : Side} {t : ℝ}
    {A : ANNS.ChapterIII.ComplexGeometry.Atlas Y} {b : A.Pure d}
    (g : Fundamental.Metric b) (hc : A.Admits ⟨m,c⟩)

namespace PolarCoordinates
variable (K : PolarCoordinates P Γ I c Φ s t)

include hc in
theorem frame_det {p : Y × ℝ} (hp : p ∈ base P Γ I)
    (R : Space n →ₗ[ℝ] Space n)
    (hR : R.det = s.out / HodgeVolume.factor g c (c p.1)) :
    ((K.L (coords c Φ p)).toLinearMap.comp R).det = -P.sign * (K.density g p).toReal := by
  have he := (K.orientation (Window.coords_maps K.cover hp)).2
  rw [LinearMap.det_comp,hR,density,indicator_of_mem hp,
    ENNReal.toReal_ofReal (K.ratio_pos g hc hp).le,ratio,← mul_div_assoc,← mul_div_assoc,
    mul_comm _ s.out]
  exact congrArg (· / HodgeVolume.factor g c (c p.1)) he

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Bundle.Trivial X (Fin 1 → ℂ)))

theorem chain {p : Y × ℝ} (hp : p ∈ base P Γ I)
    (j : C.Index) (hj : Γ p ∈ (C.chart j).source) :
    fderiv ℝ (C.chart j ∘ Γ ∘ chart c Φ) (coords c Φ p) =
      (fderiv ℝ (C.chart j ∘ param P) (σ P Γ p)).comp (K.L (coords c Φ p)) := by
  let z := coords c Φ p
  have hz : z ∈ windowSet P Γ I c Φ := Window.coords_maps K.cover hp
  have he : chart c Φ z = p := chart_coords (K.cover hp).1
  obtain ⟨hd,ha⟩ := K.toWindow.point hp.2
  have hf : DifferentiableAt ℝ (C.chart j ∘ param P) (σ P Γ p) := by
    have h₁ := (ChartTangentMaps.chart_mdifferentiable (C.chart j)
      (C.modelCover.chart_smooth j)).mdifferentiableAt (show param P (σ P Γ p) ∈ _ by rwa [ha])
    have h₂ := ((edge_smooth P).mdifferentiableOn (by simp)).mdifferentiableAt
      ((edge_open P).mem_nhds hd)
    exact mdifferentiableAt_iff_differentiableAt.mp (h₁.comp _ h₂)
  have hg := K.derivative hz
  have hf' : DifferentiableAt ℝ (C.chart j ∘ param P) ((σ P Γ ∘ chart c Φ) z) := by
    rwa [Function.comp_apply,he]
  have hh := hf'.hasFDerivAt.comp z hg
  have he' : C.chart j ∘ Γ ∘ chart c Φ =ᶠ[𝓝 z]
      (C.chart j ∘ param P) ∘ (σ P Γ ∘ chart c Φ) := by
    have hm : (Γ ∘ chart c Φ) ⁻¹' P.ambient ∈ 𝓝 z :=
      ((K.cont (chart c Φ z) hz.2).comp (chart_cont hz.1.1)).preimage_mem_nhds
        (P.open_ambient.mem_nhds hz.2)
    filter_upwards [hm] with u hu
    exact congrArg (C.chart j) (K.toWindow.point (p := chart c Φ u) hu).2.symm
  have hr := (hh.congr_of_eventuallyEq he').fderiv
  rw [Function.comp_apply (f := σ P Γ),he] at hr
  exact hr

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- R is a normalized signed frame in angular and base coordinates.
The absence of a contribution outside a patch follows from subordination. -/
def transport (hc : A.Admits ⟨m,c⟩) (hΦ : MeasurePreserving Φ volume volume)
    (hi : MeasurableSet I) (j : Y × ℝ → C.Index)
    (v : Y × ℝ → Fin n → E) (w : C^∞⟮𝓘(ℝ,E),X;𝓘(ℝ),ℝ⟯)
    (hw : tsupport w ⊆ P.ambient)
    (hj : ∀ p, Γ p ∈ (C.chart (j p)).source)
    (hf : ∀ p ∈ base P Γ I, ∃ R : Space n →ₗ[ℝ] Space n,
      R.det = s.out / HodgeVolume.factor g c (c p.1) ∧
      ∀ k, v p k = fderiv ℝ (C.chart (j p) ∘ Γ ∘ chart c Φ) (coords c Φ p)
        (R (Pi.basisFun ℝ (Fin n) k))) :
    Transport C P ((HodgeVolume.dV g).prod (volume.restrict I)) j
      (fun p => C.chart (j p) (Γ p)) v w := by
  refine ⟨σ P Γ,K.density g,K.measurable g hc hi,Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top),
    K.aemeasurable g hi _,K.change g hc hΦ hi,?_,?_⟩
  · have ha : ∀ᵐ p ∂(HodgeVolume.dV g).prod (volume.restrict I), p.2 ∈ I :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hi)
    filter_upwards [ha] with p hp he
    rw [(C.chart (j p)).left_inv (hj p)]
    by_contra h
    exact (K.density_ne g hc).mpr ⟨⟨trivial,hp⟩,
      hw (subset_tsupport _ (show Γ p ∈ Function.support w from h))⟩ he
  · filter_upwards with p hp
    have hh := (K.density_ne g hc).mp hp
    obtain ⟨hd,he⟩ := K.toWindow.point hh.2
    obtain ⟨R,hR,hv⟩ := hf p hh
    rw [(C.chart (j p)).left_inv (hj p)]
    refine ⟨hd,(C.chart (j p)).map_source (hj p),he,_,K.frame_det g hc hh R hR,?_⟩
    intro k
    rw [hv,K.chain C hh (j p) (hj p)]
    rfl

end PolarCoordinates
end
end KT3.SerreTube.Face

#print axioms KT3.SerreTube.Face.PolarCoordinates.frame_det
#print axioms KT3.SerreTube.Face.PolarCoordinates.chain
#print axioms KT3.SerreTube.Face.PolarCoordinates.transport
