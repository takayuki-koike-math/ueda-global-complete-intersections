import ResidueCohomology
import CanonicalDual

/-! # A representative of a boundary becomes exact after the coefficient inclusion -/

open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open ANNS.NonnegativeCohomology
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 7000
namespace KT3
noncomputable section
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {M N L : Serre.Coefficients A} {ι : M ⟶ N} {p : N ⟶ L} {z : ι ≫ p = 0}

private theorem after_exact {S : ShortComplex AddCommGrpCat.{0}} (_ : S.Exact) (x : S.X₁) :
    S.g (S.f x) = 0 := ConcreteCategory.congr_hom S.zero x

theorem ResidueCohomology.induced_boundary (h : (ShortComplex.mk ι p z).ShortExact)
    (q : ℕ) (x : Serre.Group A L q) :
    induced ι (q+1) (boundary h q x) = 0 := by
  apply (Underlying.compare N (q+1)).injective
  change Underlying.compare _ _ ((Underlying.D _ _).map ι (Underlying.δ h q x)) = _
  rw [map_zero,Underlying.compare_natural]
  refine (congrArg (Sheaf.H.map ((Underlying.forgetAb _).map ι) (q+1))
    (Underlying.compare_δ h q x)).trans ?_
  exact after_exact (Sheaf.H.longSequence_exact₁'.{0} (Underlying.forgetExact h) q (q+1) rfl)
    (Underlying.compare L q x)

namespace CanonicalDual
variable [T2Space X] [CompactSpace X] {r m : ℕ}
    {E : HolBundle.Object A r} (e : M ≅ E.sheaf) (b : A.Pure m)

theorem primitive_of_zero (q : ℕ) (v : Cocycles E m (q+1))
    (h : project e b (q+1) v = 0) :
    ∃ a : (dualPresentation E).Form ⊤ m q,
      v.val = (dualPresentation E).dbar ⊤ m q a := by
  let D := dualPresentation E
  have hz : classOf (D.dbar ⊤ m) (fun _ t => D.dbar_square t) (q+1) v = 0 :=
    (Serre.twisted b e (q+1)).map_eq_zero_iff.mp h
  obtain ⟨a,ha⟩ := (show v ∈ (boundary (D.dbar ⊤ m) (fun _ t => D.dbar_square t) q).range
    from (Submodule.Quotient.mk_eq_zero _).mp hz)
  exact ⟨a,congrArg Subtype.val ha.symm⟩

end CanonicalDual
end
end KT3
#print axioms KT3.ResidueCohomology.induced_boundary
#print axioms KT3.CanonicalDual.primitive_of_zero
