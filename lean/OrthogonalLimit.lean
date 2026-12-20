import ANNS.ChapterI.HilbertBasics

/-!
# The orthogonal decomposition and normalized limit in (4.14)

The geometric inputs to the last theorem are the representation in a flat
gauge, its compatibility with restriction, the positive actual pole order
in (4.13) and the exclusion of extensions of positive powers. The argument
uses the ANNS I.6.13 orthogonal projection and compactness in finite dimension.
-/

namespace KT3
open Filter Metric ANNS.ChapterI
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The decomposition is defined on the entire sequence. Only the directions
need a subsequence. The limit v lives in the ambient space of forms. -/
structure OrthogonalLimit (A : Submodule ℂ H) (η : ℕ → H) where
  a : ℕ → H
  b : ℕ → H
  split : ∀ n, η n = a n + b n
  a_mem : ∀ n, a n ∈ A
  b_mem : ∀ n, b n ∈ Aᗮ
  b_ne : ∀ n, b n ≠ 0
  a_zero : Tendsto a atTop (𝓝 0)
  b_zero : Tendsto b atTop (𝓝 0)
  φ : ℕ → ℕ
  strict : StrictMono φ
  v : H
  v_mem : v ∈ Aᗮ
  v_unit : ‖v‖ = 1
  limit : Tendsto (fun n => (‖b (φ n)‖ : ℂ)⁻¹ • b (φ n)) atTop (𝓝 v)

namespace OrthogonalLimit

variable {A : Submodule ℂ H} {η : ℕ → H} (L : OrthogonalLimit A η)

theorem norm_b_pos (n : ℕ) : 0 < ‖L.b n‖ := norm_pos_iff.mpr (L.b_ne n)

theorem norm_a_zero : Tendsto (fun n => ‖L.a n‖) atTop (𝓝 0) := by
  simpa only [norm_zero] using L.a_zero.norm

theorem norm_b_zero : Tendsto (fun n => ‖L.b n‖) atTop (𝓝 0) := by
  simpa only [norm_zero] using L.b_zero.norm

theorem unit (n : ℕ) : ‖(‖L.b n‖ : ℂ)⁻¹ • L.b n‖ = 1 := by
  rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (L.norm_b_pos n).ne']

end OrthogonalLimit

/-- Split a sequence converging to zero and extract one limiting unit
direction. No lower bound on the rate of decay of the normal component
is required. -/
theorem orthogonal_limit [FiniteDimensional ℂ H] (A : Submodule ℂ H) {η : ℕ → H}
    (hη : Tendsto η atTop (𝓝 0)) (hout : ∀ n, η n ∉ A) :
    Nonempty (OrthogonalLimit A η) := by
  let : ProperSpace H := FiniteDimensional.proper ℂ H
  have hA : IsClosed (A : Set H) := A.isClosed_of_finiteDimensional
  let : CompleteSpace A := hA.completeSpace_coe
  let P := hilbert_6_13_projection A hA
  let a (n : ℕ) : H := (P (η n)).val
  let b (n : ℕ) := η n - a n
  have ha (n : ℕ) : a n ∈ A := (P (η n)).property
  have hb (n : ℕ) : b n ∈ Aᗮ := A.sub_starProjection_mem_orthogonal (η n)
  have hn (n : ℕ) : b n ≠ 0 := by
    intro h
    exact hout n ((sub_eq_zero.mp h).symm ▸ ha n)
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have hp := (P.continuous.tendsto (0 : H)).comp hη
    rw [map_zero] at hp
    exact (continuous_subtypeVal.tendsto (0 : A)).comp hp
  have hb0 : Tendsto b atTop (𝓝 0) := by
    simpa only [sub_zero] using hη.sub ha0
  let u (n : ℕ) := (‖b n‖ : ℂ)⁻¹ • b n
  have hu (n : ℕ) : u n ∈ sphere (0 : H) 1 ∩ (Aᗮ : Set H) := by
    refine ⟨mem_sphere_zero_iff_norm.mpr ?_, Aᗮ.smul_mem _ (hb n)⟩
    simp only [u, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn n))]
  have hk := (isCompact_sphere (0 : H) 1).inter_right (hilbert_6_13_orthogonal_closed A)
  obtain ⟨v, hv, φ, hφ, ht⟩ := hk.tendsto_subseq (x := u) hu
  exact ⟨⟨a, b, fun n => (add_sub_cancel _ _).symm, ha, hb, hn, ha0, hb0, φ, hφ,
    v, hv.2, mem_sphere_zero_iff_norm.mp hv.1, ht⟩⟩

section Restriction

variable {V G F : Type*} [AddCommGroup V] [Module ℂ V] [CommGroup G] [CommGroup F]

/-- G and F represent flat line-bundle classes on X and Y. If the small
form were a restriction, the dual of its ambient gauge would extend a
positive power of the normal bundle. -/
theorem outside_range_of_inverse_power (res : V →ₗ[ℂ] H)
    (restrict : G →* F) (normal : F)
    (noExt : ∀ m : ℕ, 0 < m → ∀ L : G, restrict L ≠ normal ^ m)
    (gaugeX : V → G) (gaugeY : H → F)
    (compat : ∀ α, restrict (gaugeX α) = gaugeY (res α))
    {η : H} {m : ℕ} (hm : 0 < m) (he : gaugeY η = (normal^m)⁻¹) :
    η ∉ LinearMap.range res := by
  rintro ⟨α, rfl⟩
  apply noExt m hm (gaugeX α)⁻¹
  rw [map_inv, compat, he, inv_inv]

theorem orthogonal_limit_of_no_extension [FiniteDimensional ℂ H] (res : V →ₗ[ℂ] H)
    (restrict : G →* F) (normal : F)
    (noExt : ∀ m : ℕ, 0 < m → ∀ L : G, restrict L ≠ normal ^ m)
    (gaugeX : V → G) (gaugeY : H → F)
    (compat : ∀ α, restrict (gaugeX α) = gaugeY (res α))
    {η : ℕ → H} (hη : Tendsto η atTop (𝓝 0))
    (pole : ∀ n, ∃ m : ℕ, 0 < m ∧ gaugeY (η n) = (normal^m)⁻¹) :
    Nonempty (OrthogonalLimit (LinearMap.range res) η) := by
  apply orthogonal_limit _ hη
  intro n
  obtain ⟨m, hm, he⟩ := pole n
  exact outside_range_of_inverse_power res restrict normal noExt gaugeX gaugeY compat hm he

end Restriction
end KT3

#print axioms KT3.OrthogonalLimit.norm_b_pos
#print axioms KT3.OrthogonalLimit.norm_a_zero
#print axioms KT3.OrthogonalLimit.norm_b_zero
#print axioms KT3.OrthogonalLimit.unit
#print axioms KT3.orthogonal_limit
#print axioms KT3.outside_range_of_inverse_power
#print axioms KT3.orthogonal_limit_of_no_extension
