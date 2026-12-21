import SliceAtlasSardBase

/-! # Baire reduction to a compact set with large local images

Remove the union of open sets on which the image is meagre. Second
countability keeps the discarded image meagre. If the original image
has interior, the remaining compact set is nonempty and every one of
its relative neighborhoods still has image with interior.
-/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Classical Topology
noncomputable section
namespace KT3.CI.Sard
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {n m : ℕ} {F : H n → H m} {K : Set (H n)}

section General
variable {X Y : Type} [TopologicalSpace X] [SecondCountableTopology X] [TopologicalSpace Y]
    {f : X → Y} {s : Set X}

theorem local_meagre (h : ∀ x ∈ s, ∃ U ∈ 𝓝 x, IsMeagre (f '' (s ∩ U))) :
    IsMeagre (f '' s) := by
  choose U hu hm using fun p : s => h p.val p.property
  obtain ⟨I,hI,he⟩ := isOpen_iUnion_countable (fun p => interior (U p))
    (fun _ => isOpen_interior)
  refine IsMeagre.mono ?_ (isMeagre_biUnion hI (fun p _ => hm p))
  rintro _ ⟨x,hx,rfl⟩
  have hi : x ∈ ⋃ p ∈ I, interior (U p) := by
    rw [he]
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hu ⟨x,hx⟩)⟩
  obtain ⟨p,hp,hx'⟩ := mem_iUnion₂.mp hi
  exact mem_iUnion₂.mpr ⟨p,hp,x,⟨hx,interior_subset hx'⟩,rfl⟩

end General

def Large (F : H n → H m) (K : Set (H n)) : Prop :=
  ∀ x ∈ K, ∀ U ∈ 𝓝 x, interior (F '' (K ∩ U)) ≠ ∅

theorem large_subset (hk : IsCompact K) (hf : ContinuousOn F K)
    (hi : interior (F '' K) ≠ ∅) :
    ∃ J ⊆ K, J.Nonempty ∧ IsCompact J ∧ Large F J := by
  let D : Set (H n) := {x | ∃ U ∈ 𝓝 x, IsMeagre (F '' (K ∩ U))}
  have ho : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨U,hu,hm⟩
    filter_upwards [eventually_eventually_nhds.mpr hu] with y hy
    exact ⟨U,hy,hm⟩
  have hm : IsMeagre (F '' (K ∩ D)) := by
    apply local_meagre
    rintro x ⟨_,U,hu,h⟩
    have hs : (K ∩ D) ∩ U ⊆ K ∩ U := fun _ hy => ⟨hy.1.1,hy.2⟩
    exact ⟨U,hu,h.mono (image_mono hs)⟩
  let J := K ∩ Dᶜ
  have hj : IsCompact J := hk.inter_right ho.isClosed_compl
  have hsub : J ⊆ K := inter_subset_left
  refine ⟨J,hsub,?_,hj,?_⟩
  · by_contra he
    have h : K ⊆ K ∩ D := fun x hx => ⟨hx,Classical.byContradiction (fun h => he ⟨x,hx,h⟩)⟩
    exact hi (interior_eq_empty_iff_dense_compl.mpr
      (dense_of_mem_residual (hm.mono (image_mono h))))
  · intro x hx U hu he
    obtain ⟨T,ht,hc,hs⟩ := exists_mem_nhds_isClosed_subset hu
    have hn : IsNowhereDense (F '' (J ∩ T)) := by
      have hd := (hj.inter_right hc).image_of_continuousOn
        (hf.mono (inter_subset_left.trans hsub))
      rw [IsNowhereDense,hd.isClosed.closure_eq]
      apply Set.subset_empty_iff.mp
      rw [← he]
      exact interior_mono (image_mono (inter_subset_inter (Subset.refl J) hs))
    refine hx.2 ⟨T,ht,(hm.union hn.isMeagre).mono ?_⟩
    rintro _ ⟨y,⟨hy,hyt⟩,rfl⟩
    by_cases hyd : y ∈ D
    · exact Or.inl ⟨y,⟨hy,hyd⟩,rfl⟩
    · exact Or.inr ⟨y,⟨⟨hy,hyd⟩,hyt⟩,rfl⟩

end KT3.CI.Sard
end
#print axioms KT3.CI.Sard.local_meagre
#print axioms KT3.CI.Sard.large_subset
