import DeformedSequence

/-! # Exactness at the middle term for small deformations of a complex -/
namespace KT3
open Filter DolbeaultComplex
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000
variable {E F Z W H : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F]
  [Module ℂ F] [AddCommGroup Z] [Module ℂ Z] [AddCommGroup W] [Module ℂ W]

/-- For closed data the coexact summand of a Green decomposition vanishes. -/
theorem DolbeaultComplex.primitive_of_green (D : DolbeaultComplex E F Z)
    {G : F →ₗ[ℂ] F} (hG : D.IsGreen G) (y : F) (hy : D.δ y = 0) :
    D.d (D.dStar (G y)) = y := by
  have he : D.d (D.dStar (G y)) + D.δStar (D.δ (G y)) = y := hG y
  have hz : D.δ (D.δStar (D.δ (G y))) = 0 := by
    simpa only [map_add,D.complex,zero_add,hy] using congrArg D.δ he
  have hw := D.mid.definite (D.δStar (D.δ (G y))) (by
    rw [← D.adjointNext,hz,map_zero,LinearMap.zero_apply,Complex.zero_re])
  rwa [hw,add_zero] at he

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] {V : Submodule ℂ H}
  [TopologicalSpace E] (L : EllipticFamily V E W)

/-- This assertion is uniform over the closed input. -/
theorem EllipticFamily.exact_near (hw : Subsingleton W) :
    ∀ᶠ a in 𝓝 0, ∀ y, (L.C a).δ y = 0 → ∃ x, (L.C a).d x = y := by
  have hi := (L.C 0).laplacian_injective L.classOf L.exactness hw
  have hinv := (L.M L.order).invertible_zero (L.kernel _) (L.index _) hi
  obtain ⟨G,hG⟩ := (L.M L.order).smooth_green hinv L.regular
  filter_upwards [hG] with a ha
  exact fun y hy => ⟨_,(L.C a).primitive_of_green ha y hy⟩

end
end KT3
#print axioms KT3.DolbeaultComplex.primitive_of_green
#print axioms KT3.EllipticFamily.exact_near
