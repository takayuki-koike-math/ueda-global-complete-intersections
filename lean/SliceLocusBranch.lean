import SliceLocus

/-! # The compact connected component of a slice containing the base -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open Descent Descent.Frame AnalyticGeometry
open scoped Classical Topology
noncomputable section
namespace KT3.CI
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {n r N : ℕ} {p : Y} {x : X} {U V W : Opens X}
    {M : Modules.Mod AX.object.space.toRingedSpace}

section Component
variable [Nonempty Y] (i : A.object ⟶ AX.object) (s : Fin (r+1) → Frame.sec M ⊤) (v : H r)

theorem branch_subset : branch i s v ⊆ locus s v := connectedComponentIn_subset _ _

theorem closed_branch (hM : Modules.Invertible M) : IsClosed (branch i s v) := by
  by_cases h : i.val.base (Classical.arbitrary Y) ∈ locus s v
  · rw [branch,connectedComponentIn_eq_image h]
    exact (closed_locus s v hM).isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  rw [branch,connectedComponentIn_eq_empty h]
  exact isClosed_empty

theorem compact_branch [CompactSpace X] (hM : Modules.Invertible M) :
    IsCompact (branch i s v) := (closed_branch i s v hM).isCompact

end Component

variable {i : A.object ⟶ AX.object} {s : Fin (r+1) → Frame.sec M ⊤} {bx : AX.Pure (n+(r+1))}

theorem IsTransverse.mem_locus (h : IsTransverse i bx s) (v : H r) (p : Y) :
    i.val.base p ∈ locus s v := by
  intro W b hb j
  rw [(h.at_frame p b hb).1]
  simp

theorem IsTransverse.connected_branch [Nonempty Y] (h : IsTransverse i bx s) (v : H r) :
    IsConnected (branch i s v) :=
  isConnected_connectedComponentIn_iff.mpr (h.mem_locus v _)

theorem IsTransverse.mem_branch [ConnectedSpace Y] (h : IsTransverse i bx s) (v : H r)
    (p : Y) : i.val.base p ∈ branch i s v := by
  let f : Y → X := i.val.base
  have hc : Continuous f := i.val.base.hom.continuous
  have hp : IsPreconnected (Set.range f) := isPreconnected_range hc
  exact hp.subset_connectedComponentIn (mem_range_self (Classical.arbitrary Y))
    (range_subset_iff.mpr (h.mem_locus v)) (mem_range_self p)

end KT3.CI
end
#print axioms KT3.CI.branch_subset
#print axioms KT3.CI.closed_branch
#print axioms KT3.CI.compact_branch
#print axioms KT3.CI.IsTransverse.mem_locus
#print axioms KT3.CI.IsTransverse.connected_branch
#print axioms KT3.CI.IsTransverse.mem_branch
