import FlatExtensionClass

/-! # An edge on an open family has the same data on its union -/
open CategoryTheory TopologicalSpace Filter
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open OrderedCech.Comparison OrderedCech.TopologicalComparison OrderedCech.Comparison.BaseMap
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open scoped Topology Classical

namespace KT3.FlatExtension
noncomputable section
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}} {J G : Type} [AddCommGroup G]
    {U : J → Opens Y} {W : J → Opens X} (f : Y ⟶ X)
    (h : ∀ j p, f p ∈ W j ↔ p ∈ U j) (cov : iSup U = ⊤)

variable (W)

abbrev Domain := TopCat.of ↥(iSup W)

abbrev inclusion : Domain W ⟶ X := TopCat.ofHom ⟨Subtype.val,continuous_subtypeVal⟩

abbrev patches : J → Opens (Domain W) := family (inclusion W) W

theorem covers : iSup (patches W) = ⊤ := by
  refine top_unique (fun z _ => ?_)
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp z.property
  exact Opens.mem_iSup.mpr ⟨j,hj⟩

theorem trivializing (ht : ∀ j, ContractibleSpace ↥(W j)) :
    DegreeOne.Trivializing (patches W) := by
  intro j _
  let := ht j
  let g : C(↥(patches W j),↥(W j)) :=
    ⟨fun x => ⟨x.val.val,x.property⟩,(continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
  let u : C(↥(W j),Domain W) :=
    ⟨fun x => ⟨x.val,Opens.mem_iSup.mpr ⟨j,x.property⟩⟩,continuous_subtypeVal.subtype_mk _⟩
  exact ((id_nullhomotopic ↥(W j)).comp_right u).comp_left g

def pack (t : Fin 2 → J) : C(↥(meet W t),↥(meet (patches W) t)) where
  toFun z := ⟨⟨z.val,Opens.mem_iSup.mpr ⟨t 0,z.property 0⟩⟩,z.property⟩
  continuous_toFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

def inflate (a : Edges (patches W) G) : Edges W G := fun t =>
  ⟨(a t).val ∘ pack W t,(a t).property.comp_continuous (pack W t).continuous⟩

theorem eval_inflate (a : Edges (patches W) G) (j k : J) (p : Domain W)
    (hj : p.val ∈ W j) (hk : p.val ∈ W k) :
    Transition.value (inflate W a) j k p.val = Transition.value a j k p := by
  have hp : p.val ∈ meet W ![j,k] := by intro l; fin_cases l <;> assumption
  exact (Transition.value_eq (inflate W a) ![j,k] ⟨p.val,hp⟩).trans
    (Transition.value_eq a ![j,k] ⟨p,hp⟩).symm

theorem closed_inflate (a : Edges (patches W) G) (ha : Cech.Closed a) :
    Cech.Closed (inflate W a) := by
  apply Transition.closed_of_add
  intro j k l p hj hk hl
  let z : Domain W := ⟨p,Opens.mem_iSup.mpr ⟨j,hj⟩⟩
  rw [eval_inflate W a _ _ z hj hk,eval_inflate W a _ _ z hk hl,eval_inflate W a _ _ z hj hl]
  exact Transition.value_add a ha j k l z hj hk hl

variable {W}

include h cov in
theorem mem_union (p : Y) : f p ∈ iSup W := by
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (show p ∈ iSup U by rw [cov]; trivial)
  exact Opens.mem_iSup.mpr ⟨j,(h _ _).mpr hj⟩

def along : Y ⟶ Domain W :=
  TopCat.ofHom ⟨fun p => ⟨f p,mem_union f h cov p⟩,f.hom.continuous.subtype_mk _⟩

theorem recover (a : Edges (patches W) G) :
    FlatTrace.restrict f h (inflate W a) =
      FlatTrace.restrict (along f h cov) (W := patches W) h a := rfl

end
end KT3.FlatExtension
#print axioms KT3.FlatExtension.trivializing
#print axioms KT3.FlatExtension.eval_inflate
#print axioms KT3.FlatExtension.closed_inflate
#print axioms KT3.FlatExtension.recover
