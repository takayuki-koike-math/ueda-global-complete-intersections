import Mathlib.Topology.Neighborhoods

/-! # Simultaneous shrinking for finitely many overlap conditions -/
open Filter Set
open scoped Topology

namespace KT3.Correction

/-- A germ condition along each common closure holds on every corresponding
overlap after restricting all the patches to one open neighborhood of `S`. -/
theorem shrink {X J : Type} [TopologicalSpace X] [Finite J] {S : Set X}
    (V : J → Set X) (F : J → J → X → Prop)
    (h : ∀ j k x, x ∈ S → x ∈ closure (V j) → x ∈ closure (V k) →
      ∀ᶠ y in 𝓝 x, F j k y) :
    ∃ G : Set X, IsOpen G ∧ S ⊆ G ∧
      ∀ j k x, x ∈ G → x ∈ V j → x ∈ V k → F j k x := by
  refine ⟨⋂ j, ⋂ k, interior {x | x ∈ V j → x ∈ V k → F j k x},
    isOpen_iInter_of_finite (fun j => isOpen_iInter_of_finite (fun k => isOpen_interior)), ?_, ?_⟩
  · intro x hx
    have off (j : J) (hj : x ∉ closure (V j)) : ∀ᶠ y in 𝓝 x, y ∉ V j := by
      have e : (closure (V j))ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hj
      filter_upwards [e] with y hy hy'
      exact hy (subset_closure hy')
    refine mem_iInter.mpr fun j => mem_iInter.mpr fun k => mem_interior_iff_mem_nhds.mpr ?_
    change ∀ᶠ y in 𝓝 x, y ∈ V j → y ∈ V k → F j k y
    by_cases hj : x ∈ closure (V j)
    · by_cases hk : x ∈ closure (V k)
      · filter_upwards [h j k x hx hj hk] with y hy _ _
        exact hy
      · filter_upwards [off k hk] with y hy _ hyk
        exact (hy hyk).elim
    · filter_upwards [off j hj] with y hy hyj
      exact (hy hyj).elim
  · intro j k x hx
    exact interior_subset (mem_iInter.mp (mem_iInter.mp hx j) k)

end KT3.Correction

#print axioms KT3.Correction.shrink
