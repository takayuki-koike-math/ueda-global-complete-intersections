import ANNS.ChapterIII.LiftImmersion
import ANNS.ChapterIII.AtlasSheaf

/-! # Sections on nested open sets in complex atlases -/
open TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII.ComplexGeometry
namespace KT3.OpenCoefficient
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] (A : Atlas X) {U V : Opens X}

abbrev part (U V : Opens X) : Opens U :=
  ⟨Subtype.val ⁻¹' (V : Set X),V.isOpen.preimage continuous_subtypeVal⟩

def read (h : V ≤ U) (s : (A.openAtlas U).Ring (part U V)) : A.Ring V := by
  let a : V → ℂ := fun x => s.val ⟨⟨x.val,h x.property⟩,x.property⟩
  let g : X → ℂ := fun x => if hx : x ∈ V then a ⟨x,hx⟩ else 0
  refine ⟨a,(Atlas.mem_iff A V a).mpr ⟨g,?_,fun x => dite_eq_left x.property⟩⟩
  intro x hx
  let l : X → U := fun z => if hz : z ∈ U then ⟨z,hz⟩ else ⟨x,h hx⟩
  have le (z : X) (hz : z ∈ V) : l z = ⟨z,h hz⟩ := dite_eq_left (h hz)
  have hl : A.RegularAt (A.openAtlas U) l x := by
    apply (Atlas.to_open_iff U l).mpr
    apply (A.identity x).congr
    filter_upwards [V.isOpen.mem_nhds hx] with y hy
    rw [Function.comp_apply,le y hy]
    rfl
  have hs : l x ∈ part U V := by rw [le x hx]; exact hx
  apply ((Atlas.extend_good s hs).comp hl).congr
  filter_upwards [V.isOpen.mem_nhds hx] with y hy
  rw [Function.comp_apply,le y hy]
  exact (Atlas.extend_eq s ⟨⟨y,h hy⟩,hy⟩).trans
    (show g y = a ⟨y,hy⟩ from dite_eq_left hy).symm

def write (s : A.Ring V) : (A.openAtlas U).Ring (part U V) := by
  let a : part U V → ℂ := fun x => s.val ⟨x.val.val,x.property⟩
  refine ⟨a,(Atlas.mem_iff (A.openAtlas U) (part U V) a).mpr
    ⟨Atlas.extend s ∘ Subtype.val,fun x hx => (Atlas.extend_good s hx).comp
      ((A.open_embedding U).immersion.regular x),fun x => Atlas.extend_eq s ⟨x.val.val,x.property⟩⟩⟩

def equiv (h : V ≤ U) : (A.openAtlas U).Ring (part U V) ≃ A.Ring V :=
  ⟨read A h,write A,fun _ => Subtype.ext (funext fun _ => rfl),
    fun _ => Subtype.ext (funext fun _ => rfl)⟩

end
end KT3.OpenCoefficient
#print axioms KT3.OpenCoefficient.read
#print axioms KT3.OpenCoefficient.equiv
