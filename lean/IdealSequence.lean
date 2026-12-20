import ANNS.ChapterIII.ClosedEmbeddingLifts
import ANNS.ChapterIII.FiberScalarMaximum
import ANNS.ChapterIII.PicardRealEquivalence

/-! # Lemma 4.3. The ideal of a closed embedding and its first cohomology. -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000



open Opposite CategoryTheory.Limits AlgebraicGeometry
open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry.Picard

namespace KT3.IdealSequence
noncomputable section

variable {R S : LocRingSpC}

abbrev direct (i : S ⟶ R) : AbSheaf R.space.toTopCat :=
  (TopCat.Sheaf.pushforward AddCommGrpCat.{0} i.val.base).obj (O S)

def restriction (i : S ⟶ R) : O R ⟶ direct i where
  hom := {
    app := fun U => AddCommGrpCat.ofHom (i.val.c.app U).hom.toAddMonoidHom
    naturality := by
      intro U V f
      ext s
      exact ConcreteCategory.congr_hom (i.val.c.naturality f) s }

theorem restriction_epi {i : S ⟶ R} (hi : ClosedEmbedding.Presentation i) :
    Epi (restriction i) := by
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U s x hx
  obtain ⟨V,hV,hxV,t,ht⟩ := hi.lifts U s x hx
  exact ⟨V,hV,⟨t,ht⟩,hxV⟩

abbrev ideal (i : S ⟶ R) : AbSheaf R.space.toTopCat := kernel (restriction i)

abbrev seq (i : S ⟶ R) : ShortComplex (AbSheaf R.space.toTopCat) :=
  ShortComplex.mk (kernel.ι (restriction i)) (restriction i) (kernel.condition _)

theorem short {i : S ⟶ R} (hi : ClosedEmbedding.Presentation i) :
    (seq i).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _)
    (inferInstanceAs (Mono (kernel.ι (restriction i)))) (restriction_epi hi)

variable {Y : TopCat.{0}} [CompactSpace Y] [ConnectedSpace Y] {A : Atlas Y}

theorem scalar (s : Sections A.object.space ⊤) :
    ∃ z : ℂ, A.object.scalar z = s := by
  obtain ⟨z,hz⟩ := scalar_maximum (B := A) (v := Atlas.extend (A := A) s)
    (fun x => Atlas.extend_good s (show x ∈ (⊤ : Opens Y) from trivial))
  refine ⟨z,Subtype.ext (funext fun y => ?_)⟩
  exact (hz y).symm.trans (Atlas.extend_eq (A := A) s y)

theorem global (i : A.object ⟶ R) :
    Function.Surjective ((restriction i).hom.app (op ⊤)) := by
  intro s
  obtain ⟨z,h⟩ := scalar (A := A) s
  exact ⟨R.scalar z,(i.property z).trans h⟩

variable {i : A.object ⟶ R}

/-- The boundary in degree zero vanishes on *all* classes, by an actual lift
of the corresponding section as a global constant on the ambient manifold. -/
theorem boundary_zero (hi : ClosedEmbedding.Presentation i) (z : Hs (direct i) 0) :
    connectingS (short hi) 0 z = 0 := by
  let e := isTerminalTop (α := Opens R.space)
  obtain ⟨s,hs⟩ := global i (Sheaf.H.equiv₀ (direct i) e z)
  have he : Sheaf.H.map (restriction i) 0 ((Sheaf.H.equiv₀ (O R) e).symm s) = z := by
    rw [Sheaf.H.equiv₀_symm_naturality, hs, AddEquiv.symm_apply_apply]
  exact (congrArg (connectingS (short hi) 0) he.symm).trans (connectingS_zero (short hi) _)

theorem ideal_zero (hi : ClosedEmbedding.Presentation i)
    (hin : Function.Injective (Sheaf.H.map (restriction i) 1)) :
    Subsingleton (Hs (ideal i) 1) := by
  apply subsingleton_of_forall_eq 0
  intro z
  have hz : Sheaf.H.map (seq i).f 1 z = 0 := by
    apply hin
    rw [map_zero]
    have he := Sheaf.H.longSequence_exact₂'.{0} (short hi) 1
    exact (show ∀ {T : ShortComplex AddCommGrpCat.{0}}, T.Exact → ∀ x : T.X₁, T.g (T.f x) = 0
      from fun {T} _ x => ConcreteCategory.congr_hom T.zero x) he z
  obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₁ (short hi) z hz (n₀ := 0) rfl
  exact hy.symm.trans (boundary_zero hi y)

end
end KT3.IdealSequence

#print axioms KT3.IdealSequence.short
#print axioms KT3.IdealSequence.global
#print axioms KT3.IdealSequence.boundary_zero
#print axioms KT3.IdealSequence.ideal_zero
