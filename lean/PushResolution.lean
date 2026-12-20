import PushCohomology
import ClosedPushExact
import ANNS.ChapterII.DerivedSquareDerived
import ANNS.ChapterII.LocalDRPullExt
import ANNS.ChapterII.LocalDRRealChanged

/-! # Acyclic resolutions on a closed subspace, viewed on the ambient space

The Ext isomorphism is the actual ANNS pullback for the identity coefficient map.
On the level of global cocycles the comparison is the identity.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.BaseMap
open LocalDeRham LocalDeRham.Realized HomologicalComplex ResolutionCycles
open SheafModules SheafModules.AbelianSupports ANNS.NonnegativeCohomology

namespace KT3.ClosedPush

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4096

attribute [local instance] has_ext enough BaseMap.additive BaseMap.left BaseMap.right
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69

variable {X Y : TopCat.{0}} (f : Y ⟶ X) (hf : Topology.IsClosedEmbedding f)

theorem additive : (push f).Additive := by
  have := preservesBinaryBiproducts_of_preservesBinaryProducts (push f)
  exact Functor.additive_of_preservesBinaryBiproducts _

attribute [local instance] additive

include hf in
theorem acyclic (N : AbSheaf Y) (h : definition_3_48 (allSections Y) N) :
    definition_3_48 (allSections X) ((push f).obj N) := by
  intro q hq
  apply (IsZero.iff_id_eq_zero _).mpr
  apply ConcreteCategory.hom_ext
  intro x
  let g := (toExt X q).app ((push f).obj N)
  apply ((ConcreteCategory.isIso_iff_bijective g.hom).mp inferInstance).1
  apply (bijective f (exact f hf) N q).1
  change pullSheaf f (G := N) (𝟙 _) q ((toExt X q).hom.app _ x) =
    pullSheaf f (G := N) (𝟙 _) q ((toExt X q).hom.app _ 0)
  rw [← pull_ext, ← pull_ext]
  apply congrArg
  exact ConcreteCategory.congr_hom ((h q hq).eq_of_tgt
    (ordinaryPull f (G := N) (𝟙 _) q) 0) x |>.trans (map_zero _).symm

variable {N : AbSheaf Y} {L : CochainComplex (AbSheaf Y) ℕ}
    {a : N ⟶ L.X 0} (h : IsAcyclicResolution (allSections Y) L a)

include hf h in
theorem resolution :
    IsAcyclicResolution (allSections X) (applied (push f) L) ((push f).map a) := by
  have : PreservesFiniteColimits (push f) :=
    ((definition_3_38_shortExact (push f)).mpr fun _ hS => exact f hf hS).2
  exact DerivedSquare.map_resolution (push f) h fun n => acyclic f hf _ (h.acyclic n)

/-- Counit on each degree of the complex. -/
def counit (L : CochainComplex (AbSheaf Y) ℕ) :
    applied (inv f) (applied (push f) L) ⟶ L where
  f n := adjoint f (G := L.X n) (𝟙 _)
  comm' i j _ := (adjoint_square f (𝟙 _) (𝟙 _) _ (L.d i j)
    ((Category.comp_id _).trans (Category.id_comp _).symm))

variable {C : ℕ → Type} [∀ n, AddCommGroup (C n)] [∀ n, Module ℂ (C n)]
    {δ : ∀ n, C n →ₗ[ℂ] C (n+1)} (sq : ∀ n x, δ (n+1) (δ n x) = 0)
    (i : applied forgetℂ (ANNS.NonnegativeCohomology.complex δ sq) ≅ applied (allSections Y) L)

/-- Global sections of the direct image use the very same underlying complex. -/
def model :
    applied forgetℂ (ANNS.NonnegativeCohomology.complex δ sq) ≅ applied (allSections X) (applied (push f) L) := i

theorem comparison_pull (q : ℕ) (x : (ordinary ⊤ q).obj ((push f).obj N)) :
    Realized.comparison h sq i q (ordinaryPull f (G := N) (𝟙 _) q x) =
      Realized.comparison (resolution f hf h) sq (ClosedPush.model f sq i) q x := by
  have hs : (inv f).map ((push f).map a) ≫ (counit f L).f 0 =
      adjoint f (G := N) (𝟙 _) ≫ a :=
    (adjoint_square f (𝟙 _) (𝟙 _) _ a
      ((Category.comp_id _).trans (Category.id_comp _).symm)).symm
  have ep : (ClosedPush.model f sq i).hom ≫ DerivedAcross.link (inv f) (ordinaryUnit f) (counit f L) =
      appliedMap forgetℂ (concreteMap δ sq δ sq (fun _ => LinearMap.id) (fun _ _ => rfl))
        ≫ i.hom := by
    apply HomologicalComplex.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro s
    exact (sec_unit f (G := L.X n) (𝟙 _) ⊤ (i.hom.f n s)).symm
  refine (Realized.natural (resolution f hf h) h sq sq (ClosedPush.model f sq i) i (inv f)
    (ordinaryUnit f) _ (counit f L) (fun _ => LinearMap.id) (fun _ _ => rfl) hs ep q x).trans ?_
  obtain ⟨z,hz⟩ := (ANNS.NonnegativeCohomology.boundaries δ sq q).mkQ_surjective
    (Realized.comparison (resolution f hf h) sq (ClosedPush.model f sq i) q x)
  change ANNS.NonnegativeCohomology.classOf δ sq q z = _ at hz
  rw [← hz, cohomologyMap_classOf]
  rfl

end KT3.ClosedPush

#print axioms KT3.ClosedPush.acyclic
#print axioms KT3.ClosedPush.resolution
#print axioms KT3.ClosedPush.comparison_pull
