import ANNS.ChapterIII.SerreSheafFormula
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Lemmas 4.3 and 4.4. Serre duality and representatives in the ANNS complex. -/
open CategoryTheory TopologicalSpace
open scoped Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Serre ANNS.NonnegativeCohomology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7200
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000

namespace KT3.CanonicalDual
noncomputable section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} {n r q l : ℕ} {b : A.Pure n} {M : Coefficients A}
    {E : HolBundle.Object A r} (e : M ≅ E.sheaf) (g : Fundamental.Metric b)

/- The twist here is Ωⁿ ⊗ Mᵛ, with the order used in ANNS III.2.121. -/
include e g in
theorem twist_zero (h : q + l = n) (hz : Subsingleton (Group A M q)) :
    Subsingleton (Group A (twist b M) l) := by
  have := (finite_pair b e q l).2
  apply subsingleton_of_forall_eq 0
  intro x
  by_contra hx
  obtain ⟨u,hu⟩ := Module.Projective.exists_dual_ne_zero ℂ hx
  obtain ⟨v,hv⟩ := (induced e g h).surjective u.toContinuousLinearMap
  have hv0 := hz.elim v 0
  apply hu
  change u.toContinuousLinearMap x = 0
  rw [← hv,hv0,map_zero]
  rfl

abbrev dualPresentation (E : HolBundle.Object A r) := (HolBundle.Presentation.Dual.bundle E.data).data

abbrev Cocycles (E : HolBundle.Object A r) (n q : ℕ) := cycles ((dualPresentation E).dbar ⊤ n) q

def project (b : A.Pure n) (q : ℕ) :
    Cocycles E n q →ₗ[ℂ] Group A (twist b M) q :=
  (twisted b e q).toLinearMap.comp (classOf _ (fun _ z => (dualPresentation E).dbar_square z) q)

theorem onto (b : A.Pure n) (q : ℕ) : Function.Surjective (project e b q) :=
  (twisted b e q).surjective.comp ((boundaries ((dualPresentation E).dbar ⊤ n) (fun _ z => (dualPresentation E).dbar_square z) q).mkQ_surjective)

def representative (b : A.Pure n) (q : ℕ) (ξ : Group A (twist b M) q) :
    Cocycles E n q := Classical.choose (onto e b q ξ)

theorem represents (b : A.Pure n) (q : ℕ) (ξ : Group A (twist b M) q) :
    project e b q (representative e b q ξ) = ξ :=
  Classical.choose_spec (onto e b q ξ)

theorem closed (b : A.Pure n) (q : ℕ) (ξ : Group A (twist b M) q) :
    (dualPresentation E).dbar ⊤ n q (representative e b q ξ).val = 0 :=
  (representative e b q ξ).property

/-- Evaluation on any representative of the twisted class, in ANNS's order. -/
theorem integral_eq (h : q + l = n) (u : cycles (E.data.dbar ⊤ 0) q)
    (w : Cocycles E n l) (ξ : Group A (twist b M) l) (hw : project e b l w = ξ) :
    Serre.integral (E := E) g u.val w.val =
      induced e g h
        (ordinary b e q (classOf _ (fun _ z => E.data.dbar_square z) q u)) ξ := by
  subst ξ
  exact (induced_class e g h u w).symm

end
end KT3.CanonicalDual
#print axioms KT3.CanonicalDual.twist_zero
#print axioms KT3.CanonicalDual.represents
#print axioms KT3.CanonicalDual.closed
#print axioms KT3.CanonicalDual.integral_eq
