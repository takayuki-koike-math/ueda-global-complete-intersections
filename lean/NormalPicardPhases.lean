import ANNS.ChapterIII.UedaEdgeClass

/-! # From locally constant unit transition values to circle cochains -/
open TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open scoped Classical
namespace KT3.PhaseEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

variable {Y : TopCat.{0}} {J : Type} (O : J → Opens Y) (f : J → J → Y → ℂ)

def Parallel : Prop := ∀ j k,
  IsLocallyConstant (fun p : ↥(O j ⊓ O k) => f j k p.val) ∧
  ∀ p : ↥(O j ⊓ O k), ‖f j k p.val‖ = 1

def phase (z : ℂ) : Torus :=
  if h : ‖z‖ = 1 then Additive.ofMul ⟨z,mem_sphere_zero_iff_norm.mpr h⟩ else 0

theorem phase_value {z : ℂ} (h : ‖z‖ = 1) : point (phase z) = z := by
  rw [phase,dite_eq_left h]
  rfl

def edges (h : Parallel O f) : Edges O Torus := fun t =>
  ⟨fun p => phase (f (t 0) (t 1) p.val),
    (((h (t 0) (t 1)).1).comp phase).comp_continuous (show Continuous
      (fun p : meet O t => (⟨p.val,p.property 0,p.property 1⟩ :
        ↥(O (t 0) ⊓ O (t 1)))) from continuous_subtypeVal.subtype_mk _)⟩

theorem read (h : Parallel O f) {j k : J} {p : Y} (hj : p ∈ O j) (hk : p ∈ O k) :
    transition (edges O f h) j k p = f j k p := by
  have hp : p ∈ meet O ![j,k] := by intro l; fin_cases l <;> assumption
  exact (congrArg point (Transition.value_eq (edges O f h) ![j,k] ⟨p,hp⟩)).trans
    (phase_value ((h j k).2 ⟨p,hj,hk⟩))

theorem ext {a b : Edges O Torus}
    (h : ∀ j k p, p ∈ O j → p ∈ O k → transition a j k p = transition b j k p) :
    a = b := by
  funext t
  apply Subtype.ext
  funext p
  apply point_injective
  have e := h (t 0) (t 1) p.val (p.property 0) (p.property 1)
  rw [transition,transition,Transition.value_eq a t p,Transition.value_eq b t p] at e
  exact e

end
end KT3.PhaseEdge
#print axioms KT3.PhaseEdge.read
#print axioms KT3.PhaseEdge.ext
