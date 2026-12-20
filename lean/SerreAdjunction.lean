module

public import ANNS.ChapterIII.SerreSheafFormula
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # ANNS III.2.121. Contravariance of the Serre transpose on compact manifolds

The maps on ordinary cohomology may connect different spaces and degrees.
A separate comparison on representatives is needed to identify a proposed
geometric map with the transpose. -/

@[expose] public section
noncomputable section
open CategoryTheory TopologicalSpace
open ANNS.NonnegativeCohomology
namespace ANNS.ChapterIII.ComplexGeometry.Serre
open HolBundle HolBundle.Presentation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 7400

namespace Adjoint

variable {X Y Z : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
    {A : Atlas X} {B : Atlas Y} {C : Atlas Z}
    {M : Coefficients A} {N : Coefficients B} {P : Coefficients C}
    {r s t n m k p q j l a c : ℕ}
    {b : A.Pure n} {d : B.Pure m} {f : C.Pure k}
    {E : Object A r} {F : Object B s} {G : Object C t}
    (e : M ≅ E.sheaf) (g : Fundamental.Metric b) (h : p+l = n)
    (e' : N ≅ F.sheaf) (g' : Fundamental.Metric d) (h' : q+a = m)
    (e'' : P ≅ G.sheaf) (g'' : Fundamental.Metric f) (h'' : j+c = k)

/-- The other direction of the perfect pairing, with the same integral. -/
def right : Group A (twist b M) l ≃ₗ[ℂ] Module.Dual ℂ (Group A M p) := by
  have := (finite_pair b e p l).2
  let u := (induced e g h).toLinearEquiv.trans LinearMap.toContinuousLinearMap.symm
  exact (Module.evalEquiv ℂ _).trans u.dualMap

theorem right_apply (w : Group A (twist b M) l) (x : Group A M p) :
    right e g h w x = induced e g h x w := rfl

theorem right_metric (g₂ : Fundamental.Metric b) :
    right e g h = right e g₂ h := by
  apply LinearEquiv.ext
  intro w
  apply LinearMap.ext
  intro x
  rw [right_apply, right_apply, induced_metric e g g₂]

/-- Adjoint of an ordinary cohomology map relative to the two Serre forms. -/
def transpose (u : Group A M p →ₗ[ℂ] Group B N q) :
    Group B (twist d N) a →ₗ[ℂ] Group A (twist b M) l :=
  (right e g h).symm.toLinearMap.comp (u.dualMap.comp (right e' g' h').toLinearMap)

theorem transpose_apply (u : Group A M p →ₗ[ℂ] Group B N q)
    (w : Group B (twist d N) a) (x : Group A M p) :
    induced e g h x (transpose e g h e' g' h' u w) = induced e' g' h' (u x) w := by
  rw [← right_apply, ← right_apply]
  unfold transpose
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

theorem transpose_unique (u : Group A M p →ₗ[ℂ] Group B N q)
    (v : Group B (twist d N) a →ₗ[ℂ] Group A (twist b M) l)
    (hv : ∀ w x, induced e g h x (v w) = induced e' g' h' (u x) w) :
    v = transpose e g h e' g' h' u := by
  apply LinearMap.ext
  intro w
  apply (right e g h).injective
  apply LinearMap.ext
  intro x
  rw [right_apply, right_apply, hv, transpose_apply]

theorem transpose_id :
    transpose e g h e g h LinearMap.id = LinearMap.id := by
  symm
  apply transpose_unique
  intro w x
  rfl

theorem transpose_comp (u : Group A M p →ₗ[ℂ] Group B N q)
    (v : Group B N q →ₗ[ℂ] Group C P j) :
    transpose e g h e'' g'' h'' (v.comp u) =
      (transpose e g h e' g' h' u).comp (transpose e' g' h' e'' g'' h'' v) := by
  symm
  apply transpose_unique
  intro w x
  rw [LinearMap.comp_apply, transpose_apply, transpose_apply]
  rfl

theorem transpose_surjective {u : Group A M p →ₗ[ℂ] Group B N q} (hu : Function.Injective u) :
    Function.Surjective (transpose e g h e' g' h' u) :=
  (right e g h).symm.surjective.comp
    ((LinearMap.dualMap_surjective_of_injective hu).comp (right e' g' h').surjective)

theorem transpose_injective {u : Group A M p →ₗ[ℂ] Group B N q} (hu : Function.Surjective u) :
    Function.Injective (transpose e g h e' g' h' u) :=
  (right e g h).symm.injective.comp
    ((LinearMap.dualMap_injective_of_surjective hu).comp (right e' g' h').injective)

theorem transpose_metric (g₂ : Fundamental.Metric b) (g₃ : Fundamental.Metric d)
    (u : Group A M p →ₗ[ℂ] Group B N q) :
    transpose e g h e' g' h' u = transpose e g₂ h e' g₃ h' u := by
  unfold transpose
  rw [right_metric e g h g₂, right_metric e' g' h' g₃]

end Adjoint
end ANNS.ChapterIII.ComplexGeometry.Serre
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.Adjoint.right_apply
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.Adjoint.right_metric
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.Adjoint.transpose_apply
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.Adjoint.transpose_unique
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.Adjoint.transpose_id
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.Adjoint.transpose_comp
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.Adjoint.transpose_surjective
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.Adjoint.transpose_injective
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.Adjoint.transpose_metric
