import UedaTypeLinearization.Theorem38Batch
import Mathlib.Topology.Sets.Opens

/-! # Realize finitely many germ conditions along a compact subspace

The compact pairwise shrinking theorem comes from the singular-curve project.
The output has the original index set, including on disconnected overlaps.
-/
open TopologicalSpace Set Filter
open scoped Topology Classical
namespace KT3.Linearization
set_option maxHeartbeats 900000

theorem realize {X Y J : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace Y] [Fintype J]
    {e : Y → X} (he : Continuous e) (hi : Function.Injective e)
    (U : J → Opens Y) (cov : iSup U = ⊤)
    (F : J → X → Prop) (G : J → J → X → Prop)
    (hf : ∀ j p, p ∈ U j → ∀ᶠ x in 𝓝 (e p), F j x)
    (hg : ∀ j k p, p ∈ U j → p ∈ U k → ∀ᶠ x in 𝓝 (e p), G j k x) :
    ∃ W : J → Opens X, (∀ y, e y ∈ iSup W) ∧
      (∀ j x, x ∈ W j → F j x) ∧ ∀ j k x, x ∈ W j → x ∈ W k → G j k x := by
  have hcov : (Set.univ : Set Y) ⊆ ⋃ j, (U j : Set Y) := by
    intro p hp
    exact mem_iUnion.mpr (Opens.mem_iSup.mp (show p ∈ iSup U from cov.symm ▸ hp))
  obtain ⟨L,hL,hLU,hCL⟩ := isCompact_univ.finite_compact_cover Finset.univ
    (fun j => (U j : Set Y)) (fun j _ => (U j).isOpen)
    (by simpa only [Finset.mem_univ,iUnion_true] using hcov)
  have hc : (Set.univ : Set Y) ⊆ ⋃ j, L j := by
    rw [hCL]
    simp only [Finset.mem_univ,iUnion_true,subset_refl]
  let K := fun j => e '' L j
  have hc' : Set.range e ⊆ ⋃ j, K j := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp (hc (mem_univ p))
    exact mem_iUnion.mpr ⟨j,p,hj,rfl⟩
  let V := fun j => interior {x | F j x}
  let R := fun j k => interior {x | G j k x}
  have hv (j : J) : K j ⊆ V j := by
    rintro _ ⟨p,hp,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (hf j p (hLU j hp))
  have hr (j k : J) : K j ∩ K k ⊆ R j k := by
    rintro _ ⟨⟨p,hp,rfl⟩,q,hq,h⟩
    obtain rfl := hi h
    exact mem_interior_iff_mem_nhds.mpr (hg j k _ (hLU j hp) (hLU k hq))
  obtain ⟨W,ho,_,hW,hR,hw⟩ :=
    SiegelMajorant.Theorem38.finite_compact_cover_shrink _ K V R hc'
      (fun j => (hL j).image he) (fun _ => isOpen_interior) hv (fun _ _ => isOpen_interior) hr
  exact ⟨fun j => ⟨_,ho j⟩,fun p => Opens.mem_iSup.mpr
    (mem_iUnion.mp (hw (mem_range_self p))),fun j _ hx => interior_subset (hW j hx),
    fun j k _ hj hk => interior_subset (hR j k ⟨hj,hk⟩)⟩

end KT3.Linearization
#print axioms KT3.Linearization.realize
