module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # A criterion for exactness of a candidate transpose

Suppose i, δ is exact, δ is onto, and t is an onto map to the same finite
dimensional space. If t kills the image of i, t and δ differ by a unique
automorphism. No scalar normalization follows from these hypotheses.
-/

@[expose] public section
namespace ANNS.ChapterIII.ComplexGeometry.Serre.Adjoint
noncomputable section

variable {L K T : Type*} [AddCommGroup L] [Module ℂ L]
    [AddCommGroup K] [Module ℂ K] [AddCommGroup T] [Module ℂ T]
    [FiniteDimensional ℂ T] {i : L →ₗ[ℂ] K} {δ t : K →ₗ[ℂ] T}

theorem compare_onto (he : Function.Exact i δ) (hδ : Function.Surjective δ)
    (ht : Function.Surjective t) (hi : ∀ z, t (i z) = 0) :
    ∃! a : T ≃ₗ[ℂ] T, ∀ y, a (δ y) = t y := by
  obtain ⟨s, hs⟩ := δ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hδ)
  have hr (y : T) : δ (s y) = y := DFunLike.congr_fun hs y
  let u := t.comp s
  have hu (y : K) : u (δ y) = t y := by
    obtain ⟨z, hz⟩ := (he (s (δ y) - y)).mp (by rw [map_sub, hr, sub_self])
    change t (s (δ y)) = t y
    rw [← sub_eq_zero, ← map_sub, ← hz, hi]
  have hb : Function.Surjective u := by
    intro z
    obtain ⟨y, rfl⟩ := ht z
    exact ⟨δ y, hu y⟩
  let a := LinearEquiv.ofBijective u ⟨u.injective_iff_surjective.mpr hb, hb⟩
  refine ⟨a, hu, ?_⟩
  intro b h
  apply LinearEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := hδ x
  exact (h y).trans (hu y).symm

theorem exact_of_onto (he : Function.Exact i δ) (hδ : Function.Surjective δ)
    (ht : Function.Surjective t) (hi : ∀ z, t (i z) = 0) :
    Function.Exact i t := by
  obtain ⟨a, ha, _⟩ := compare_onto he hδ ht hi
  intro y
  rw [← ha, a.map_eq_zero_iff, he y]

end
end ANNS.ChapterIII.ComplexGeometry.Serre.Adjoint
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.Adjoint.compare_onto
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.Adjoint.exact_of_onto
