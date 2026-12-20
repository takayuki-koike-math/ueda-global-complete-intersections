import ANNS.ChapterII.CechBaseSingular

/-! # Comparison of cohomology under exact direct image

For an exact pushforward the canonical ANNS pullback with identity
coefficient morphism is bijective in every degree. In particular this
identifies the map, including its compatibility with connecting morphisms,
without choosing an abstract isomorphism of the cohomology groups.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.BaseMap

namespace KT3.ClosedPush

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 230000
attribute [local instance] has_ext enough BaseMap.left

variable {X Y : TopCat.{0}} (f : Y ⟶ X)

private theorem pushRight : (push f).IsRightAdjoint := (adj f).isRightAdjoint
attribute [local instance] pushRight

/-- The inverse image is left exact, so its right adjoint preserves injectives. -/
theorem injective_obj (I : AbSheaf Y) [hi : Injective I] : Injective ((push f).obj I) :=
  (adj f).map_injective I hi

/-- In degree zero the comparison is the identity on global sections. -/
theorem bijective_zero (G : AbSheaf Y) :
    Function.Bijective (pullSheaf f (G := G) (𝟙 ((push f).obj G)) 0) := by
  have h : ∀ s : S ((push f).obj G).obj ⊤,
      pullSheaf f (G := G) (𝟙 ((push f).obj G)) 0 ((atTop _).symm s) =
        (atTop G).symm s := fun s => pullSheaf_section f (G := G) (𝟙 _) s
  constructor
  · intro x y hxy
    obtain ⟨s,rfl⟩ := (atTop ((push f).obj G)).symm.surjective x
    obtain ⟨t,rfl⟩ := (atTop ((push f).obj G)).symm.surjective y
    rw [h,h] at hxy
    exact congrArg _ ((atTop G).symm.injective hxy)
  · intro y
    obtain ⟨s,rfl⟩ := (atTop G).symm.surjective y
    exact ⟨_,h s⟩

/-- Exactness is used only for the short sequences defining the dimension shift. -/
theorem bijective
    (exact : ∀ {S : ShortComplex (AbSheaf Y)}, S.ShortExact → (S.map (push f)).ShortExact)
    (G : AbSheaf Y) (n : ℕ) :
    Function.Bijective (pullSheaf f (G := G) (𝟙 ((push f).obj G)) n) := by
  induction n generalizing G with
  | zero => exact bijective_zero f G
  | succ n ih =>
    have ht := exact (seq G)
    have : Injective ((row G).map (push f)).X₂ := injective_obj f (row G).X₂
    have hδ (z : Hs ((push f).obj (row G).X₃) n) :
        pullSheaf f (G := G) (𝟙 _) (n+1) (connectingS ht n z) =
          connectingS (seq G) n (pullSheaf f (G := (row G).X₃) (𝟙 _) n z) :=
      pullSheaf_delta f ht (seq G) (𝟙 _) (𝟙 _) (𝟙 _)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm) z
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨z,rfl⟩ := connectingS_surj ht n x
      rw [hδ] at hx
      obtain ⟨y,hy⟩ := connectingS_kernel (seq G) _ hx
      obtain ⟨t,rfl⟩ := (ih (row G).X₂).2 y
      have hz : Sheaf.H.map ((push f).map (row G).g) n t = z :=
        (ih (row G).X₃).1 ((pullSheaf_square f (𝟙 _) (𝟙 _) _ (row G).g
          ((Category.comp_id _).trans (Category.id_comp _).symm) t).trans hy)
      rw [← hz]
      exact connectingS_zero ht t
    · intro y
      obtain ⟨z,rfl⟩ := connectingS_surj (seq G) n y
      obtain ⟨t,rfl⟩ := (ih (row G).X₃).2 z
      exact ⟨_,hδ t⟩

end KT3.ClosedPush

#print axioms KT3.ClosedPush.injective_obj
#print axioms KT3.ClosedPush.bijective_zero
#print axioms KT3.ClosedPush.bijective
