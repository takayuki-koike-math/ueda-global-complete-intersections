import ANNS.ChapterIII.UedaEdgeClass

/-! # Restricting a flat cocycle on an open family along a continuous map -/
open CategoryTheory TopologicalSpace Filter
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open scoped Topology Classical
namespace KT3.FlatTrace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 650000

variable {X Y : TopCat.{0}} {J G : Type} [AddCommGroup G]
    {U : J → Opens Y} {W : J → Opens X} (f : Y ⟶ X)
    (h : ∀ j p, f p ∈ W j ↔ p ∈ U j)

def restrict (h : ∀ j p, f p ∈ W j ↔ p ∈ U j) (a : Edges W G) : Edges U G := fun t =>
  ⟨fun p => (a t).val ⟨f p.val,fun l => (h _ _).mpr (p.property l)⟩,
    (a t).property.comp_continuous (show Continuous
      (fun p : meet U t => (⟨f p.val,fun l => (h _ _).mpr (p.property l)⟩ : meet W t)) from
        (f.hom.continuous.comp continuous_subtypeVal).subtype_mk _)⟩

theorem eval (a : Edges W G) (j k : J) (p : Y) (hj : p ∈ U j) (hk : p ∈ U k) :
    Transition.value (restrict f h a) j k p = Transition.value a j k (f p) := by
  have hp : p ∈ meet U ![j,k] := by intro l; fin_cases l <;> assumption
  exact (Transition.value_eq (restrict f h a) ![j,k] ⟨p,hp⟩).trans
    (Transition.value_eq a ![j,k] ⟨f p,fun l => (h _ _).mpr (hp l)⟩).symm

theorem closed (a : Edges W G) (ha : Cech.Closed a) : Cech.Closed (restrict f h a) := by
  apply Transition.closed_of_add
  intro j k l p hj hk hl
  rw [eval f h a _ _ p hj hk,eval f h a _ _ p hk hl,eval f h a _ _ p hj hl]
  exact Transition.value_add a ha j k l (f p) ((h _ _).mpr hj) ((h _ _).mpr hk) ((h _ _).mpr hl)

theorem germ (a : Edges W Torus) (j k : J) (p : Y) (hj : p ∈ U j) (hk : p ∈ U k) :
    ∀ᶠ x in 𝓝 (f p), transition a j k x = transition (restrict f h a) j k p := by
  let S : Set X := (W j : Set X) ∩ W k
  let y : S := ⟨f p,(h _ _).mpr hj,(h _ _).mpr hk⟩
  let V := {x : S | Transition.value a j k x = Transition.value a j k y}
  have ho : IsOpen V := (Transition.value_local a j k) {Transition.value a j k y}
  have hv := ((show IsOpen S from (W j).isOpen.inter (W k).isOpen).isOpenMap_subtypeVal) V ho
  filter_upwards [hv.mem_nhds (show f p ∈ Subtype.val '' V from ⟨y,rfl,rfl⟩)] with x hx
  obtain ⟨z,hz,rfl⟩ := hx
  rw [transition,transition,eval f h a j k p hj hk]
  exact congrArg ANNS.ChapterIII.UedaEstimate.point hz

end
end KT3.FlatTrace
#print axioms KT3.FlatTrace.eval
#print axioms KT3.FlatTrace.closed
#print axioms KT3.FlatTrace.germ
