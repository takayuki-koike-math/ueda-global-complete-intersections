import BulkJacobian

/-! # Oriented coordinates suffice for the full-dimensional transport

In a compatible orientation the scalar density is the signed real Jacobian
divided by the Hermitian factor. Normalize the first basis vector only.
The other frame vectors are unchanged. -/
namespace KT3.SerreTube.Bulk
open ANNS ANNS.BoxFormStokes Filter Topology MeasureTheory TopologicalSpace Set
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open scoped Manifold ContDiff ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 6000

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

def first (n : ℕ) (r : ℝ) : Model n →ₗ[ℝ] Model n :=
  Matrix.toLin' (Matrix.diagonal fun k : Fin (n+1) => if k = 0 then r else 1)

theorem det_first (n : ℕ) (r : ℝ) : (first n r).det = r := by
  rw [first,LinearMap.det_toLin',Matrix.det_diagonal]
  simp

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SigmaCompactSpace X] {d m n : ℕ} {A : Atlas X} {b : A.Pure d}
    (g : Fundamental.Metric b) (c : OpenPartialHomeomorph X (H m))
    (hc : A.Admits ⟨m,c⟩)
    (Φ : Model n ≃L[ℝ] H m) (hΦ : MeasurePreserving Φ volume volume)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    {Ω : Set X} (P : ANNS.EmbeddedBoundary.Patch E Ω n)
    (L : Model n → Model n →L[ℝ] Model n)

def normalizedMap (x : X) : Model n →ₗ[ℝ] Model n :=
  (L (Φ.symm (c x))).toLinearMap.comp (first n (HodgeVolume.factor g c (c x))⁻¹)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Bundle.Trivial X (Fin 1 → ℂ)))
    (j : X → C.Index) (y : X → E) (v : X → Fin (n+1) → E)

/-- The only frame identity needed is the chain rule relating normalized
Hermitian coordinates to the chosen atlas for evaluating forms. -/
def Transport.of_chart (hc : A.Admits ⟨m,c⟩) (hΦ : MeasurePreserving Φ volume volume)
    (hΩ : IsClosed Ω) (cover : Ω ∩ P.ambient ⊆ c.source)
    (hl : ContinuousOn L (footprint c Φ P))
    (hd : ∀ z ∈ footprint c Φ P,
      HasFDerivWithinAt (P.coord ∘ chart c Φ) (L z) (footprint c Φ P) z)
    (hs : ∀ z ∈ footprint c Φ P, 0 < P.sign * (L z).det)
    (hf : ∀ᵐ x ∂HodgeVolume.dV g, x ∈ Ω ∩ P.ambient →
      x ∈ (C.chart (j x)).source ∧ y x = C.chart (j x) x ∧
      ∀ k, v x k = fderiv ℝ (C.chart (j x) ∘ P.param) (P.coord x)
        (normalizedMap g c Φ L x (Pi.basisFun ℝ (Fin (n+1)) k))) :
    Transport C P (HodgeVolume.dV g) j y v := by
  let S := Ω ∩ P.ambient
  let f : X → ℝ := fun x => P.sign * (L (Φ.symm (c x))).det / HodgeVolume.factor g c (c x)
  let ρ : X → ℝ≥0∞ := fun x => ENNReal.ofReal (S.indicator f x)
  have hm : MapsTo (Φ.symm ∘ c) S (footprint c Φ P) :=
    fun x hx => ⟨x,hx,(Φ.apply_symm_apply (c x)).symm⟩
  have hp (x) (hx : x ∈ S) := HodgeVolume.factor_pos g hc (c.map_source (cover hx))
  have hpos (x) (hx : x ∈ S) : 0 < f x := div_pos (hs _ (hm hx)) (hp x hx)
  have hρ : Measurable ρ := by
    apply Measurable.ennreal_ofReal
    apply measurable_zero_extension (hΩ.measurableSet.inter P.open_ambient.measurableSet)
    have h₀ : ContinuousOn (Φ.symm ∘ c) S :=
      Φ.symm.continuous.comp_continuousOn (c.continuousOn.mono cover)
    have h₁ := ContinuousLinearMap.continuous_det.comp_continuousOn (hl.comp h₀ hm)
    have h₂ := (HodgeVolume.factor_smooth g hc).continuousOn.comp
      (c.continuousOn.mono cover) (fun _ hx => c.map_source (cover hx))
    exact (continuousOn_const.mul h₁).div h₂ (fun x hx => (hp x hx).ne')
  have hz (x) : ρ x ≠ 0 ↔ x ∈ S := by
    by_cases h : x ∈ S
    · exact iff_of_true (by
        dsimp [ρ]
        rw [indicator_of_mem h]
        exact (ENNReal.ofReal_pos.mpr (hpos x h)).ne') h
    · simp [ρ,h]
  refine ⟨ρ,hρ,Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top),
    coord_aemeasurable g P ρ hz,patch_change g c hc Φ hΦ P ρ hΩ cover hρ hz L hd ?_,
    Eventually.of_forall hz,?_⟩
  · intro z hz'
    have hx : chart c Φ z ∈ S := by
      obtain ⟨x,hx,he⟩ := hz'
      change c.symm (Φ z) ∈ _
      rwa [← he,c.left_inv (cover hx)]
    have he : c (chart c Φ z) = Φ z := by
      obtain ⟨x,hx',he'⟩ := hz'
      apply c.right_inv
      rw [← he']
      exact c.map_source (cover hx')
    have hδ := hp _ hx
    rw [he] at hδ
    have hdet := abs_of_pos (hs z hz')
    rw [abs_mul,P.unit_sign,one_mul] at hdet
    dsimp only [ρ,factor]
    rw [indicator_of_mem hx,← ENNReal.ofReal_mul hδ.le]
    dsimp only [f]
    rw [he,Φ.symm_apply_apply,mul_div_cancel₀ _ hδ.ne',hdet]
  · filter_upwards [hf] with x h hx
    refine ⟨(h hx).1,(h hx).2.1,normalizedMap g c Φ L x,?_,(h hx).2.2⟩
    have hu : P.sign * P.sign = 1 := by
      rw [← sq,← sq_abs,P.unit_sign,one_pow]
    dsimp only [ρ,normalizedMap]
    rw [indicator_of_mem (show x ∈ S from hx),ENNReal.toReal_ofReal (hpos x hx).le,
      LinearMap.det_comp,det_first]
    dsimp only [f,ContinuousLinearMap.det]
    rw [div_eq_mul_inv,← mul_assoc,← mul_assoc,hu,one_mul]

end
end KT3.SerreTube.Bulk

#print axioms KT3.SerreTube.Bulk.det_first
#print axioms KT3.SerreTube.Bulk.Transport.of_chart
