import CohomologyRestriction
import ResidueStalks

/-! # Scalar linearity of the natural direct image comparison. -/
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry.CartanSerre
open OrderedCech.Comparison.BaseMap
open Oka.Grauert.Serre (mult)
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.ImageComparison
noncomputable section

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} (i : A.object ⟶ AX.object)
  (M : Serre.Coefficients A) (q : ℕ)

abbrev direct := (Modules.direct i.val.toShHom).obj M
abbrev forget (M : Serre.Coefficients A) : AbSheaf Y :=
  (Underlying.forgetAb (structureSheaf A.object)).obj M

theorem scalars (c : ℂ) :
    mult (direct i M) (AX.object.scalar c) =
      (push i.val.base).map (mult M (A.object.scalar c)) := by
  ext U t
  let V := (Opens.map i.val.base).obj U.unop
  let s : M.val.obj (op V) := t
  have he : (i.val.c.app U).hom (Ringed.constants AX.object.space AX.object.scalar U.unop c) =
      Ringed.constants A.object.space A.object.scalar V c :=
    (LocRingSpC.compatible_iff _).mp i.property U.unop c
  exact congrArg (fun a : (structureSheaf A.object).obj.obj (op V) => a • s) he

abbrev raw : Hs (forget (direct i M)) q →+ Hs (forget M) q :=
  pullSheaf i.val.base (G := forget M) (𝟙 ((push i.val.base).obj (forget M))) q

theorem respects (c : ℂ) (u : Hs (forget (direct i M)) q) :
    raw i M q (Sheaf.H.map (mult (direct i M) (AX.object.scalar c)) q u) =
    Sheaf.H.map (mult M (A.object.scalar c)) q (raw i M q u) := by
  refine pullSheaf_square i.val.base (G := forget M) (G' := forget M)
    (𝟙 _) (𝟙 _) _ _ ?_ u
  rw [Category.comp_id,Category.id_comp]
  exact scalars i M c

def comparison : Serre.Group AX (direct i M) q →ₗ[ℂ] Serre.Group A M q where
  toFun u := (Underlying.compare M q).symm
    (raw i M q (Underlying.compare (direct i M) q u))
  map_add' u v := by
    exact map_add ((Underlying.compare M q).symm.toAddMonoidHom.comp
      ((raw i M q).comp (Underlying.compare (direct i M) q).toAddMonoidHom)) u v
  map_smul' c u := by
    apply (Underlying.compare M q).injective
    let v := (Underlying.compare M q).symm (raw i M q (Underlying.compare (direct i M) q u))
    change (Underlying.compare M q) ((Underlying.compare M q).symm
      (raw i M q (Underlying.compare (direct i M) q (AX.object.scalar c • u)))) =
        (Underlying.compare M q) (A.object.scalar c • v)
    rw [AddEquiv.apply_symm_apply]
    refine (congrArg (raw i M q) (compare_smul (direct i M) (AX.object.scalar c) q u)).trans ?_
    refine (respects i M q c (Underlying.compare (direct i M) q u)).trans ?_
    refine Eq.trans ?_ (compare_smul M (A.object.scalar c) q v).symm
    exact congrArg (Sheaf.H.map (mult M (A.object.scalar c)) q)
      ((Underlying.compare M q).apply_symm_apply _).symm

theorem comparison_bijective (h : Function.Bijective (raw i M q)) :
    Function.Bijective (comparison i M q) :=
  (Underlying.compare M q).symm.bijective.comp (h.comp (Underlying.compare (direct i M) q).bijective)

end
end KT3.ImageComparison
#print axioms KT3.ImageComparison.scalars
#print axioms KT3.ImageComparison.respects
#print axioms KT3.ImageComparison.comparison
#print axioms KT3.ImageComparison.comparison_bijective
