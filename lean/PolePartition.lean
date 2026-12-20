module

public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Smooth weights on a neighbourhood of a closed subset

At each centre only the indices whose closed supports contain the centre
need be retained. The remaining terms vanish on a common neighbourhood.
-/

@[expose] public section
noncomputable section
namespace KT3
open Set Function Filter Topology
open scoped Manifold ContDiff Classical

structure PolePartition (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M ι : Type} [TopologicalSpace M] [ChartedSpace E M] [Fintype ι]
    (Z : Set M) (U : ι → Set M) where
  χ : ι → M → ℝ
  smooth : ∀ j, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ (χ j)
  nonneg : ∀ j x, 0 ≤ χ j x
  sub : ∀ j, tsupport (χ j) ⊆ U j
  total : ∀ x ∈ Z, ∀ᶠ y in 𝓝 x, ∑ j, χ j y = 1

namespace PolePartition

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M ι : Type} [TopologicalSpace M] [ChartedSpace E M] [Fintype ι]
    {Z : Set M} {U : ι → Set M}

theorem exists_of_cover [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    [CompactSpace M] [T2Space M] (hZ : IsClosed Z) (ho : ∀ j, IsOpen (U j))
    (hU : Z ⊆ ⋃ j, U j) : Nonempty (PolePartition E Z U) := by
  obtain ⟨K,hK,hZK,hKU⟩ := exists_compact_between hZ.isCompact (isOpen_iUnion ho) hU
  obtain ⟨f,hf⟩ : ∃ f : SmoothPartitionOfUnity ι 𝓘(ℝ,E) M K, f.IsSubordinate U :=
    SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) hK.isClosed U ho hKU
  refine ⟨fun j => f j,fun j => (f j).contMDiff,f.nonneg,hf,?_⟩
  intro x hx
  filter_upwards [isOpen_interior.eventually_mem (hZK hx)] with y hy
  simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one (interior_subset hy)

def ofCover [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
    [CompactSpace M] [T2Space M] (hZ : IsClosed Z) (ho : ∀ j, IsOpen (U j))
    (hU : Z ⊆ ⋃ j, U j) : PolePartition E Z U :=
  Classical.choice (exists_of_cover E hZ ho hU)

variable {E} (P : PolePartition E Z U) {x : M}

def active (x : M) : Finset ι :=
  Finset.univ.filter fun j => x ∈ tsupport (P.χ j)

theorem mem_active {j : ι} : j ∈ P.active x ↔ x ∈ tsupport (P.χ j) := by
  simp [active]

/-- Region on which the weights can be used for points of a small tube. -/
def region : Set M := interior {y | ∑ j, P.χ j y = 1}

theorem open_region : IsOpen P.region := isOpen_interior

theorem sub_region : Z ⊆ P.region := fun x hx => mem_interior_iff_mem_nhds.mpr (P.total x hx)

theorem active_nonempty (hx : x ∈ P.region) : (P.active x).Nonempty := by
  by_contra hn
  have h : ∑ j, P.χ j x = 1 := interior_subset hx
  have he : ∑ j, P.χ j x = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    by_contra hj
    exact hn ⟨j,P.mem_active.mpr (subset_tsupport _ hj)⟩
  exact zero_ne_one (he.symm.trans h)

theorem fixed_region (ho : ∀ j, IsOpen (U j)) (hx : x ∈ P.region) :
    ∀ᶠ y in 𝓝 x, (∀ j ∈ P.active x, y ∈ U j) ∧
      (∀ j ∉ P.active x, P.χ j y = 0) ∧ ∑ j ∈ P.active x, P.χ j y = 1 := by
  have h : ∀ᶠ y in 𝓝 x, ∀ j, (j ∈ P.active x → y ∈ U j) ∧
      (j ∉ P.active x → P.χ j y = 0) := by
    apply eventually_all.mpr
    intro j
    by_cases hj : j ∈ P.active x
    · filter_upwards [(ho j).eventually_mem (P.sub j (P.mem_active.mp hj))] with y hy
      exact ⟨fun _ => hy,fun hn => (hn hj).elim⟩
    · have hm : x ∈ (tsupport (P.χ j))ᶜ := fun h => hj (P.mem_active.mpr h)
      filter_upwards [(isClosed_tsupport _).isOpen_compl.eventually_mem hm] with y hy
      exact ⟨fun h => (hj h).elim,fun _ => not_ne_iff.mp fun h => hy (subset_tsupport _ h)⟩
  have ht : ∀ᶠ y in 𝓝 x, ∑ j, P.χ j y = 1 := mem_interior_iff_mem_nhds.mp hx
  filter_upwards [h,ht] with y hy he
  refine ⟨fun j => (hy j).1,fun j => (hy j).2,?_⟩
  exact (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => (hy j).2 hj)).trans he

theorem fixed (ho : ∀ j, IsOpen (U j)) (hx : x ∈ Z) :
    ∀ᶠ y in 𝓝 x, (∀ j ∈ P.active x, y ∈ U j) ∧
      (∀ j ∉ P.active x, P.χ j y = 0) ∧ ∑ j ∈ P.active x, P.χ j y = 1 :=
  P.fixed_region ho (P.sub_region hx)

theorem coordinate [IsManifold 𝓘(ℝ,E) ∞ M] (j : ι) {c : OpenPartialHomeomorph M E}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) :
    ContDiffOn ℝ ∞ (P.χ j ∘ c.symm) c.target :=
  contMDiffOn_iff_contDiffOn.mp ((P.smooth j).comp_contMDiffOn
    (contMDiffOn_symm_of_mem_maximalAtlas hc))

end PolePartition
end KT3
end
#print axioms KT3.PolePartition.exists_of_cover
#print axioms KT3.PolePartition.ofCover
#print axioms KT3.PolePartition.mem_active
#print axioms KT3.PolePartition.open_region
#print axioms KT3.PolePartition.sub_region
#print axioms KT3.PolePartition.active_nonempty
#print axioms KT3.PolePartition.fixed_region
#print axioms KT3.PolePartition.fixed
#print axioms KT3.PolePartition.coordinate