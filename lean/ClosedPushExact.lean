import ANNS.ChapterII.CechBaseSingular

/-! # Exactness of direct image for a closed embedding -/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.Comparison.BaseMap

namespace KT3.ClosedPush

universe u
variable {X Y : TopCat.{u}} (f : Y ⟶ X)

/-- The largest open part of `U` whose inverse image is `W`. -/
private theorem extend (hf : Topology.IsClosedEmbedding f) {U : Opens X} {x : X}
    (hx : x ∈ U) {W : Opens Y} (hW : W ≤ pre f U)
    (hy : ∀ y, f y = x → y ∈ W) :
    ∃ V : Opens X, V ≤ U ∧ x ∈ V ∧ pre f V = W := by
  let D : Opens X := ⟨(f '' (W : Set Y)ᶜ)ᶜ, (hf.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨U ⊓ D, inf_le_left, ⟨hx, ?_⟩, ?_⟩
  · rintro ⟨y, h, he⟩
    exact h (hy y he)
  · apply le_antisymm
    · intro y h
      by_contra hn
      exact h.2 ⟨y, hn, rfl⟩
    · intro y h
      refine ⟨hW h, ?_⟩
      rintro ⟨z, hz, he⟩
      exact hz ((hf.isEmbedding.injective he).symm ▸ h)

/-- Local lifts over the image extend to neighborhoods upstairs. Away from
the closed image the direct image has only the zero section locally. -/
theorem epi (hf : Topology.IsClosedEmbedding f) {F G : AbSheaf Y}
    (a : F ⟶ G) (ha : Epi a) : Epi ((push f).map a) := by
  refine (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
    ((TopCat.Presheaf.isLocallySurjective_iff _).mpr ?_)
  intro U s x hx
  by_cases h : x ∈ Set.range f
  · obtain ⟨y, rfl⟩ := h
    have hs := (TopCat.Sheaf.isLocallySurjective_iff_epi a).mpr ha
    obtain ⟨W, hW, hlift, hy⟩ :=
      (TopCat.Presheaf.isLocallySurjective_iff a.hom).mp hs (pre f U) s y hx
    obtain ⟨V, hV, hv, e⟩ := extend f hf hx hW (fun z he ↦
      (hf.isEmbedding.injective he).symm ▸ hy)
    subst W
    exact ⟨V, hV, hlift, hv⟩
  · obtain ⟨V, hV, hv, e⟩ := extend f hf hx (W := ⊥) bot_le
      (fun y he ↦ (h ⟨y, he⟩).elim)
    refine ⟨V, hV, ⟨0, ?_⟩, hv⟩
    apply TopCat.Presheaf.section_ext G (pre f V)
    intro y hy
    rw [e] at hy
    exact False.elim hy

/-- Direct image under a closed embedding takes short exact sequences
of sheaves of abelian groups to short exact sequences. -/
theorem exact (hf : Topology.IsClosedEmbedding f)
    {S : ShortComplex (AbSheaf Y)} (h : S.ShortExact) : (S.map (push f)).ShortExact := by
  have : Mono S.f := h.mono_f
  exact {
    exact := h.exact.map_of_mono_of_preservesKernel (push f) h.mono_f inferInstance
    mono_f := (inferInstance : Mono ((push f).map S.f))
    epi_g := epi f hf S.g h.epi_g
  }

end KT3.ClosedPush

#print axioms KT3.ClosedPush.epi
#print axioms KT3.ClosedPush.exact