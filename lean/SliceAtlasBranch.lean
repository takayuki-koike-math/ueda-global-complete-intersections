import SliceAtlas
import SliceLocusLocal

/-! # Manifold structures on the full regular slice and the component containing the base -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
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

open Descent Descent.Frame
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {N n r : ℕ} {M : Modules.Mod AX.object.space.toRingedSpace}
    {bx : AX.Pure N} (i : A.object ⟶ AX.object)
    (s : Fin (r+1) → Frame.sec M ⊤) (v : H r)
    (hM : Modules.Invertible M) (hr : Regular bx s v) (hd : N = n+r)

include hM hr hd in
theorem locus_atlas :
    ∃ h : IsSubmanifold AX (locus s v), h.atlas.Pure n := by
  apply slice_submanifold bx hd (closed_locus s v hM)
  intro p
  obtain ⟨W,hw,⟨a⟩⟩ := slice_frame hM p.val
  refine ⟨constraints s v a,constraints_good s v a hw,?_,hr _ p.property W a hw⟩
  filter_upwards [W.isOpen.eventually_mem hw] with z hz
  exact mem_locus_iff s v a hz

include hM hr hd in
theorem locus_submanifold : IsSubmanifold AX (locus s v) :=
  (locus_atlas s v hM hr hd).choose

theorem locus_pure : (locus_submanifold s v hM hr hd).atlas.Pure n :=
  (locus_atlas s v hM hr hd).choose_spec

variable [Nonempty Y]

include hM hr hd in
theorem branch_atlas :
    ∃ h : IsSubmanifold AX (branch i s v), h.atlas.Pure n := by
  subst N
  apply slice_submanifold bx rfl (closed_branch i s v hM)
  intro p
  obtain ⟨W,hw,⟨a⟩⟩ := slice_frame hM p.val
  have hs := hr _ (branch_subset i s v p.property) W a hw
  refine ⟨constraints s v a,constraints_good s v a hw,?_,hs⟩
  filter_upwards [W.isOpen.eventually_mem hw,
    regular_near_branch i bx s v a hw p.property hs] with z hz he
  exact he.trans (mem_locus_iff s v a hz)

include hM hr hd in
theorem branch_submanifold : IsSubmanifold AX (branch i s v) :=
  (branch_atlas i s v hM hr hd).choose

theorem branch_pure : (branch_submanifold i s v hM hr hd).atlas.Pure n :=
  (branch_atlas i s v hM hr hd).choose_spec

end KT3.CI
end
#print axioms KT3.CI.locus_submanifold
#print axioms KT3.CI.locus_pure
#print axioms KT3.CI.branch_submanifold
#print axioms KT3.CI.branch_pure
