import CanonicalDual
import AnnsElliptic

/-! # Proposition 4.1, Step 1. Identification of the middle cohomology

The untwisted complex is read in the ANNS Dolbeault resolution of the canonical
twist of the dual bundle. The class in degree q+1 is the Serre identification
of the quotient class of a closed form. The selected initial representative
is in degree q.
-/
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

namespace KT3
noncomputable section
open CanonicalDual
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n r q : ℕ}
    {M : Coefficients A} {B : HolBundle.Object A r}
    {E F Z : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup Z] [Module ℂ Z]

/-- Reading the three terms of the complex in local holomorphic frames. -/
structure DolbeaultRead (D : DolbeaultComplex E F Z) (B : HolBundle.Object A r) (n q : ℕ) where
  prev : E ≃ₗ[ℂ] (dualPresentation B).Form ⊤ n q
  mid : F ≃ₗ[ℂ] (dualPresentation B).Form ⊤ n (q+1)
  next : Z ≃ₗ[ℂ] (dualPresentation B).Form ⊤ n (q+1+1)
  read_d : ∀ x, mid (D.d x) = (dualPresentation B).dbar ⊤ n q (prev x)
  read_δ : ∀ y, next (D.δ y) = (dualPresentation B).dbar ⊤ n (q+1) (mid y)

namespace DolbeaultRead
variable {D : DolbeaultComplex E F Z} (R : DolbeaultRead D B n q)

/-- Restriction of the middle identification to cocycles. -/
def readCycles : LinearMap.ker D.δ ≃ₗ[ℂ] Cocycles B n (q+1) where
  toFun y := ⟨R.mid y.val, by
    change (dualPresentation B).dbar ⊤ n (q+1) (R.mid y.val) = 0
    rw [← R.read_δ, LinearMap.mem_ker.mp y.property, map_zero]⟩
  invFun t := ⟨R.mid.symm t.val, by
    apply LinearMap.mem_ker.mpr
    apply R.next.injective
    rw [R.read_δ, LinearEquiv.apply_symm_apply, map_zero]
    exact t.property⟩
  left_inv y := Subtype.ext (R.mid.symm_apply_apply y.val)
  right_inv t := Subtype.ext (R.mid.apply_symm_apply t.val)
  map_add' y z := Subtype.ext (map_add R.mid y.val z.val)
  map_smul' c y := Subtype.ext (map_smul R.mid c y.val)

variable [T2Space X] [CompactSpace X] (e : M ≅ B.sheaf) (b : A.Pure n)

def classOf : LinearMap.ker D.δ →ₗ[ℂ] Group A (twist b M) (q+1) :=
  (project e b (q+1)).comp R.readCycles.toLinearMap

theorem onto : Function.Surjective (R.classOf e b) :=
  (CanonicalDual.onto e b (q+1)).comp R.readCycles.surjective

/-- Vanishing of the class means exactly that a global primitive exists. -/
theorem exactness : Function.Exact D.toCycles (R.classOf e b) := by
  intro y
  let d := (dualPresentation B).dbar ⊤ n
  have hd : ∀ j x, d (j+1) (d j x) = 0 := fun _ x => (dualPresentation B).dbar_square x
  change twisted b e (q+1) (ANNS.NonnegativeCohomology.classOf d hd (q+1) (R.readCycles y)) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff]
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (show R.readCycles y ∈ (boundary d hd q).range from
      (Submodule.Quotient.mk_eq_zero _).mp h)
    refine ⟨R.prev.symm u,Subtype.ext (R.mid.injective ?_)⟩
    change R.mid (D.d (R.prev.symm u)) = R.mid y.val
    rw [R.read_d, LinearEquiv.apply_symm_apply]
    exact congrArg Subtype.val hu
  · rintro ⟨x,rfl⟩
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨R.prev x, Subtype.ext (R.read_d x).symm⟩

theorem closed (ξ : Group A (twist b M) q) :
    D.d (R.prev.symm (representative e b q ξ).val) = 0 := by
  apply R.mid.injective
  rw [R.read_d, LinearEquiv.apply_symm_apply, map_zero]
  exact CanonicalDual.closed e b q ξ

end DolbeaultRead
end
end KT3

#print axioms KT3.DolbeaultRead.readCycles
#print axioms KT3.DolbeaultRead.classOf
#print axioms KT3.DolbeaultRead.onto
#print axioms KT3.DolbeaultRead.exactness
#print axioms KT3.DolbeaultRead.closed
