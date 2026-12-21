import ANNS.ChapterIII.ClosedEmbeddingLifts
import ANNS.ChapterIII.NowhereZeroUnits

/-! # Lifting a holomorphic unit through a closed immersion near a point -/
open CategoryTheory TopologicalSpace Filter Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open Descent Descent.Frame
open scoped Topology Classical
namespace KT3.FlatIdeal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    {U V W : Opens X} {O : Opens Y} {y : Y}


abbrev pre (i : A.object ⟶ AX.object) (U : Opens X) : Opens Y :=
  (Opens.map i.val.base).obj U

theorem mono (i : A.object ⟶ AX.object) (h : V ≤ U) : pre i V ≤ pre i U :=
  fun _ hx => h hx

include hi in
theorem small (hu : i.val.base y ∈ U) (ho : y ∈ O) :
    ∃ V : Opens X, i.val.base y ∈ V ∧ V ≤ U ∧ pre i V ≤ O := by
  have hi' : Topology.IsEmbedding (show Y → X from i.val.base) := hi.closed.isEmbedding
  obtain ⟨t,ht,he⟩ := hi'.isOpen_iff.mp O.isOpen
  refine ⟨U ⊓ ⟨t,ht⟩,⟨hu,?_⟩,inf_le_left,?_⟩
  · exact show y ∈ (show Y → X from i.val.base) ⁻¹' t from he.symm ▸ ho
  · intro p hp
    change p ∈ (O : Set Y)
    rw [← he]
    exact hp.2

theorem unit_near {x : X} (hx : x ∈ U) (t : AX.Ring U)
    (ht : AX.object.value (U := U) ⟨x,hx⟩ t ≠ 0) :
    ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧
      IsUnit (resR (X := AX.object.space.toRingedSpace) h t) := by
  have hn : Atlas.extend t x ≠ 0 :=
    ne_of_eq_of_ne ((Atlas.extend_eq t ⟨x,hx⟩).trans (Atlas.value (A := AX) (W := U) t ⟨x,hx⟩).symm) ht
  obtain ⟨s,hs,ho,hm⟩ := mem_nhds_iff.mp ((Atlas.extend_good t hx).continuousAt.eventually_ne hn)
  let V : Opens X := U ⊓ ⟨s,ho⟩
  have h : V ≤ U := inf_le_left
  refine ⟨V,h,⟨hx,hm⟩,(Atlas.isUnit_iff (A := AX) (U := V) _).mpr ?_⟩
  intro p
  have hp : Atlas.extend t p.val ≠ 0 := hs p.property.2
  exact ne_of_eq_of_ne (Atlas.extend_eq t ⟨p.val,h p.property⟩).symm hp

include hi in
theorem liftUnit (hy : i.val.base y ∈ U)
    (s : (R A.object.space.toRingedSpace (pre i U))ˣ) :
    ∃ (V : Opens X) (h : V ≤ U), i.val.base y ∈ V ∧
      ∃ t : (R AX.object.space.toRingedSpace V)ˣ,
        i.val.c.app (op V) t.val = resR (mono i h) s.val := by
  obtain ⟨T,hT,hyT,t,ht⟩ := hi.lifts U s.val (i.val.base y) hy
  have he : i.val.c.app (op T) t = resR (mono i hT) s.val := ht
  have hv : AX.object.value (U := T) ⟨i.val.base y,hyT⟩ t ≠ 0 := by
    rw [← LocRingSpC.remark_3_95 i (V := T) ⟨y,hyT⟩ t,he]
    exact ((s.isUnit.map (resR (mono i hT))).map (A.object.value (U := pre i T) ⟨y,hyT⟩)).ne_zero
  obtain ⟨V,h,hyV,hu⟩ := unit_near (AX := AX) hyT t hv
  refine ⟨V,h.trans hT,hyV,hu.unit,?_⟩
  have hn : i.val.c.app (op V) (resR (X := AX.object.space.toRingedSpace) h t) =
      resR (mono i h) (i.val.c.app (op T) t) :=
    ConcreteCategory.congr_hom (i.val.c.naturality (homOfLE h).op) t
  rw [he] at hn
  exact hn.trans (Descent.Atlas.compR (mono i h) (mono i hT) s.val)

end
end KT3.FlatIdeal
#print axioms KT3.FlatIdeal.small
#print axioms KT3.FlatIdeal.unit_near
#print axioms KT3.FlatIdeal.liftUnit
