import ResidueCohomology
import ANNS.ChapterII.UnderlyingComparison
import Mathlib.Algebra.Exact.Basic

/-! # Lemma 4.4. Exactness of the cohomology maps of the residue sequence. -/
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open Serre
attribute [local instance] OrderedCech.has_ext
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


/-- The terminal zero of the residue cohomology sequence follows from
vanishing in degree q+1 of its middle sheaf, via the Ext boundary. -/
theorem onto_boundary (q : ℕ) (hz : Subsingleton (Group A N (q+1))) :
    Function.Surjective (boundary (A := A) h q) := by
  intro x
  have he : Subsingleton (Underlying.H N (q+1)) := by
    constructor
    intro u v
    apply (Underlying.compare N (q+1)).symm.injective
    exact hz.elim _ _
  obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₁ (Underlying.forgetExact h)
    (Underlying.compare M (q+1) x) (he.elim _ _) (n₀ := q) rfl
  obtain ⟨w,rfl⟩ := (Underlying.compare L q).surjective y
  exact ⟨w, (Underlying.compare M (q+1)).injective ((Underlying.compare_δ h q w).trans hy)⟩

theorem residue_segment {K : Type} [AddCommGroup K] [Module ℂ K] {q : ℕ}
    (e : Group A L q ≃ₗ[ℂ] K) (hz : Subsingleton (Group A N (q+1))) :
    Function.Exact (e.toLinearMap.comp (induced p q))
      ((boundary h q).comp e.symm.toLinearMap) ∧
    Function.Surjective ((boundary h q).comp e.symm.toLinearMap) :=
  ⟨transported h e,(onto_boundary h q hz).comp e.symm.surjective⟩

end
end KT3.ResidueCohomology
#print axioms KT3.ResidueCohomology.onto_boundary
#print axioms KT3.ResidueCohomology.residue_segment
