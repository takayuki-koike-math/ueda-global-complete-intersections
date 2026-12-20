import ClosedPrimitives
import ANNS.ChapterIII.NormalExpansion

/-! # Applying normalized integration to the adapted hypersurface coordinates -/

namespace KT3.Primitive
open Filter ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open scoped Topology

variable {B W J : Type} [Zero W] {d : ℕ} (C : Charts J (H (d + 1)))

/-- Scalar version of the adapted final coordinate. -/
noncomputable def normalCoord (d : ℕ) : H (d + 1) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).comp (Slice.last d 1)

theorem normalCoord_zero {z : H (d + 1)} (h : normalCoord d z = 0) :
    Slice.last d 1 z = 0 := by
  ext i
  fin_cases i
  exact h

theorem adapted_of_axis
    (axis : ∀ j p, p ∈ C.Y j → ∀ᶠ z in 𝓝 p,
      C.w j z = Slice.last d 1 z 0 ∧ (Slice.last d 1 z = 0 → z ∈ C.Y j)) :
    Adapted C (normalCoord d) := by
  intro j p hp
  have h := axis j p hp
  exact ⟨h.self_of_nhds.1.symm.trans (C.zero j p hp),
    h.mono fun _ hz he => hz.2 (normalCoord_zero he)⟩

/-- Direct input to the primitive argument of Proposition 4.1.
The last hypothesis states that zero pullback kills tangent vectors.
All chart conditions are local around the zero section. -/
theorem primitives_of_pullback
    (axis : ∀ j p, p ∈ C.Y j → ∀ᶠ z in 𝓝 p,
      C.w j z = Slice.last d 1 z 0 ∧ (Slice.last d 1 z = 0 → z ∈ C.Y j))
    (res : B → W) (localForm : B → J → H (d + 1) → H (d + 1) →L[ℂ] ℂ)
    (closed : ∀ v j p, p ∈ C.Y j → ∀ᶠ z in 𝓝 p, ClosedAt (localForm v j) z)
    (changes : ∀ v, FormChanges C (localForm v))
    (pullback : ∀ v, res v = 0 → ∀ j p, p ∈ C.Y j →
      ∀ u, Slice.last d 1 u = 0 → localForm v j p u = 0) :
    ∀ v, res v = 0 → ∃ f, Hol C f ∧ Glues C f ∧ VanishesOnY C f ∧
      ∀ j p, p ∈ C.Y j → localForm v j =ᶠ[𝓝 p] fderiv ℂ (f j) := by
  intro v hv
  let e : H (d + 1) := fun _ => 1
  have he : normalCoord d e = 1 := rfl
  exact primitive C (adapted_of_axis C axis) he (localForm v) (closed v) (changes v)
    (fun j p hp u hu => pullback v hv j p hp u (normalCoord_zero hu))

/-- In the standard slice splitting, the inclusion of a tangent vector
is `u ↦ (u, 0)`. Evaluation of the restriction uses only this inclusion. -/
theorem primitives_of_restriction {W' : Type} [AddCommGroup W'] [Module ℂ W']
    (axis : ∀ j p, p ∈ C.Y j → ∀ᶠ z in 𝓝 p,
      C.w j z = Slice.last d 1 z 0 ∧ (Slice.last d 1 z = 0 → z ∈ C.Y j))
    (res : B → W') (localForm : B → J → H (d + 1) → H (d + 1) →L[ℂ] ℂ)
    (closed : ∀ v j p, p ∈ C.Y j → ∀ᶠ z in 𝓝 p, ClosedAt (localForm v j) z)
    (changes : ∀ v, FormChanges C (localForm v))
    (read : J → H (d + 1) → W' →ₗ[ℂ] H d →L[ℂ] ℂ)
    (pullback : ∀ v j p, p ∈ C.Y j → ∀ u : H d,
      localForm v j p ((Slice.blocks d 1).symm (u, 0)) = read j p (res v) u) :
    ∀ v, res v = 0 → ∃ f, Hol C f ∧ Glues C f ∧ VanishesOnY C f ∧
      ∀ j p, p ∈ C.Y j → localForm v j =ᶠ[𝓝 p] fderiv ℂ (f j) := by
  apply primitives_of_pullback C axis res localForm closed changes
  intro v hv j p hp u hu
  have he : ((Slice.blocks d 1 u).1, (0 : H 1)) = Slice.blocks d 1 u :=
    Prod.ext rfl hu.symm
  have h := pullback v j p hp (Slice.blocks d 1 u).1
  rw [he, ContinuousLinearEquiv.symm_apply_apply, hv, map_zero] at h
  exact h

end KT3.Primitive

#print axioms KT3.Primitive.normalCoord_zero
#print axioms KT3.Primitive.adapted_of_axis
#print axioms KT3.Primitive.primitives_of_pullback
#print axioms KT3.Primitive.primitives_of_restriction