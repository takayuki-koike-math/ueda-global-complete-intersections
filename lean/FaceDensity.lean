import FaceWindow
import BulkOrientation

/-! # Tangential Jacobian density on either side of the tube -/
namespace KT3.SerreTube.Face
open Filter Topology MeasureTheory TopologicalSpace Set
open ANNS.BoxFormStokes ANNS.EmbeddedBoundary
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open scoped ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6500

private theorem measurable_zero_extension {X : Type} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {S : Set X} {f : X → ℝ}
    (hs : MeasurableSet S) (hf : ContinuousOn f S) : Measurable (S.indicator f) := by
  have hm := (continuousOn_iff_continuous_domRestrict.mp hf).measurable
  intro T ht
  have h₁ : MeasurableSet (S ∩ f ⁻¹' T) := by
    rw [show S ∩ f ⁻¹' T = Subtype.val '' ((S.domRestrict f) ⁻¹' T) by
      ext x
      constructor
      · exact fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.property,hx⟩]
    exact (MeasurableEmbedding.subtypeVal hs).measurableSet_image' (hm ht)
  have he : (S.indicator f) ⁻¹' T =
      (S ∩ f ⁻¹' T) ∪ (Sᶜ ∩ (fun _ : X => (0:ℝ)) ⁻¹' T) := by
    ext x
    by_cases h : x ∈ S <;> simp [h]
  rw [he]
  exact h₁.union (hs.compl.inter (measurable_const ht))

variable {Y : Type} [TopologicalSpace Y] {X E : Type}
    [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    {Ω : Set X} {d m n : ℕ} (P : Patch E Ω n) (Γ : Y × ℝ → X)
    (I : Set ℝ) (c : OpenPartialHomeomorph Y (H m)) (Φ : Space n ≃L[ℝ] H m × ℝ)
    (s : Side) (t : ℝ)

/-- F is the local change from (radius, angle, base) into the ANNS patch.
Only its *full* orientation and the defining function are used. -/
structure PolarCoordinates extends Window P Γ I where
  cover : base P Γ I ⊆ c.source ×ˢ univ
  F : Model n → Model n
  slice : ∀ z ∈ windowSet P Γ I c Φ, ∀ᶠ w in 𝓝 z,
    tail n (F (insert t w)) = σ P Γ (chart c Φ w)
  smooth : ∀ z ∈ windowSet P Γ I c Φ, ContDiffAt ℝ 1 F (insert t z)
  radial : ∀ z ∈ windowSet P Γ I c Φ, Defining s t F (insert t z)
  positive : ∀ z ∈ windowSet P Γ I c Φ, 0 < P.sign * (fderiv ℝ F (insert t z)).det

namespace PolarCoordinates
variable {P Γ I c Φ s t} (K : PolarCoordinates P Γ I c Φ s t)

def L (z : Space n) := tangent (fderiv ℝ K.F (insert t z))

theorem derivative {z : Space n} (hz : z ∈ windowSet P Γ I c Φ) :
    HasFDerivAt (σ P Γ ∘ chart c Φ) (K.L z) z :=
  (tangent_hasFDerivAt ((K.smooth z hz).differentiableAt one_ne_zero).hasFDerivAt).congr_of_eventuallyEq
    ((K.slice z hz).mono fun _ he => he.symm)

theorem continuous_L : ContinuousOn K.L (windowSet P Γ I c Φ) := by
  intro z hz
  have h := ((K.smooth z hz).continuousAt_fderiv one_ne_zero).comp
    (f := insert t) (insert_hasFDerivAt t z).continuousAt
  exact (continuousAt_const.clm_comp (h.clm_comp continuousAt_const)).continuousWithinAt

theorem orientation {z : Space n} (hz : z ∈ windowSet P Γ I c Φ) :
    0 < |(K.L z).det| ∧ s.out * (K.L z).det = -P.sign * |(K.L z).det| :=
  (K.radial z hz).orientation ((K.smooth z hz).differentiableAt one_ne_zero).hasFDerivAt
    (insert_zero t z) P.unit_sign (K.positive z hz)

variable {A : Atlas Y} {b : A.Pure d} (g : Fundamental.Metric b) (hc : A.Admits ⟨m,c⟩)

def ratio (p : Y × ℝ) := |(K.L (coords c Φ p)).det| / HodgeVolume.factor g c (c p.1)

def density (p : Y × ℝ) := ENNReal.ofReal ((base P Γ I).indicator (K.ratio g) p)

include hc in
theorem ratio_pos {p : Y × ℝ} (hp : p ∈ base P Γ I) : 0 < K.ratio g p :=
  div_pos (K.orientation (Window.coords_maps K.cover hp)).1
    (HodgeVolume.factor_pos g hc (c.map_source (K.cover hp).1))

include hc in
theorem density_ne {p : Y × ℝ} : K.density g p ≠ 0 ↔ p ∈ base P Γ I := by
  by_cases h : p ∈ base P Γ I
  · rw [density,indicator_of_mem h]
    exact iff_of_true (ENNReal.ofReal_pos.mpr (K.ratio_pos g hc h)).ne' h
  · simp [density,h]

variable [MeasurableSpace Y] [BorelSpace Y]

include hc in
theorem measurable (hi : MeasurableSet I) : Measurable (K.density g) := by
  apply Measurable.ennreal_ofReal
  apply measurable_zero_extension (K.toWindow.measurable hi)
  have h₀ : ContinuousOn (fun p : Y × ℝ => c p.1) (base P Γ I) :=
    c.continuousOn.comp continuous_fst.continuousOn (fun _ h => (K.cover h).1)
  have h₁ : ContinuousOn (coords c Φ) (base P Γ I) :=
    Φ.symm.continuous.comp_continuousOn (h₀.prodMk continuous_snd.continuousOn)
  have h₂ := ContinuousLinearMap.continuous_det.comp_continuousOn
    (K.continuous_L.comp h₁ (Window.coords_maps K.cover))
  have h₃ := (HodgeVolume.factor_smooth g hc).continuousOn.comp h₀
    (fun _ hp => c.map_source (K.cover hp).1)
  exact h₂.abs.div h₃ (fun _ hp => (HodgeVolume.factor_pos g hc (c.map_source (K.cover hp).1)).ne')

section Signed
variable {P : Patch E Ω (n+1)} {Φ : Space (n+1) ≃L[ℝ] H m × ℝ}
    (K : PolarCoordinates P Γ I c Φ s t)

def normalizedMap (p : Y × ℝ) : Space (n+1) →ₗ[ℝ] Space (n+1) :=
  (K.L (coords c Φ p)).toLinearMap.comp
    (Bulk.first n (s.out / HodgeVolume.factor g c (c p.1)))

omit [MeasurableSpace Y] [BorelSpace Y] in
include hc in
theorem determinant {p : Y × ℝ} (hp : p ∈ base P Γ I) :
    (K.normalizedMap g p).det = -P.sign * (K.density g p).toReal := by
  have he := (K.orientation (Window.coords_maps K.cover hp)).2
  rw [normalizedMap,LinearMap.det_comp,Bulk.det_first,density,indicator_of_mem hp,
    ENNReal.toReal_ofReal (K.ratio_pos g hc hp).le,ratio,← mul_div_assoc,← mul_div_assoc,
    mul_comm _ s.out]
  exact congrArg (· / HodgeVolume.factor g c (c p.1)) he

end Signed
end PolarCoordinates
end
end KT3.SerreTube.Face

#print axioms KT3.SerreTube.Face.PolarCoordinates.orientation
#print axioms KT3.SerreTube.Face.PolarCoordinates.measurable
#print axioms KT3.SerreTube.Face.PolarCoordinates.determinant
