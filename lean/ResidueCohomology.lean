import ANNS.ChapterIII.SerreSheafGroup
import ANNS.ChapterII.UnderlyingComparison
import Mathlib.Algebra.Exact.Basic

/-! # Lemma 4.4. Exactness of the cohomology maps of the residue sequence. -/
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open Serre
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

namespace KT3.ResidueCohomology
noncomputable section
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {M N L : Coefficients A} {ι : M ⟶ N} {p : N ⟶ L} {z : ι ≫ p = 0}
    (h : (ShortComplex.mk ι p z).ShortExact)

def induced (f : N ⟶ L) (q : ℕ) : Group A N q →ₗ[ℂ] Group A L q where
  toFun x := (Underlying.D _ q).map f x
  map_add' x y := ((Underlying.D _ q).map f).hom.map_add x y
  map_smul' c x := ((Underlying.D _ q).map f).hom.map_smul (A.object.scalar c) x

def boundary (q : ℕ) : Group A L q →ₗ[ℂ] Group A M (q+1) where
  toFun x := Underlying.δ h q x
  map_add' x y := (Underlying.δ h q).hom.map_add x y
  map_smul' c x := (Underlying.δ h q).hom.map_smul (A.object.scalar c) x

theorem exact (q : ℕ) :
    Function.Exact (induced (A := A) p q) (boundary (A := A) h q) :=
  fun x => Underlying.kernel_iff h x

variable {K : Type} [AddCommGroup K] [Module ℂ K] {q : ℕ}

/-- Transport across the direct image comparison for the middle group. -/
theorem transported (e : Group A L q ≃ₗ[ℂ] K) :
    Function.Exact (e.toLinearMap.comp (induced p q))
      ((boundary h q).comp e.symm.toLinearMap) := by
  intro y
  change boundary h q (e.symm y) = 0 ↔ ∃ x, e (induced p q x) = y
  rw [exact h q (e.symm y)]
  exact exists_congr fun x => e.eq_symm_apply

end
end KT3.ResidueCohomology
#print axioms KT3.ResidueCohomology.exact
#print axioms KT3.ResidueCohomology.transported
