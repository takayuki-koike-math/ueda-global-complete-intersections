module

public import ANNS.ChapterIII.UedaConnectedGauge

/-! # Recovering unitary phases from an additive potential cocycle

The local potentials themselves need not be locally constant. Their
differences represent the specified real cocycle in units of turns. -/

@[expose] public section
noncomputable section
open CategoryTheory TopologicalSpace
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000

namespace ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I : Type} {U : I → Opens X}

def turnEdges (d : Edges U ℝ) : Edges U Torus := cm U (change X turn) 1 d

theorem turnEdges_closed {d : Edges U ℝ} (hd : Closed d) : Closed (turnEdges d) := by
  unfold Closed turnEdges
  rw [d_cm,hd,map_zero]

theorem turnEdges_value (d : Edges U ℝ) {j k : I} {x : X}
    (hj : x ∈ U j) (hk : x ∈ U k) :
    Transition.value (turnEdges d) j k x = turn (Transition.value d j k x) := by
  have h : x ∈ meet U ![j,k] := by
    intro l
    fin_cases l
    · exact hj
    exact hk
  rw [Transition.value,dite_eq_left h,Transition.value,dite_eq_left h]
  rfl

/-- Equality of classes on the given cover produces constant unit phases
on its connected members. -/
theorem phase_of_turn_class (hu : iSup U = ⊤)
    (hc : ∀ i, IsConnected (U i : Set X))
    {a : Edges U Torus} {d : Edges U ℝ} (ha : Closed a) (hd : Closed d)
    (he : onClass X turn (classOf hu d hd) = classOf hu a ha)
    (p : I → X → ℝ) (hp : ∀ j k x, x ∈ U j → x ∈ U k →
      Transition.value d j k x = p k x - p j x) :
    ∃ c : I → ℂ, (∀ j, ‖c j‖ = 1) ∧ ∀ j k x, x ∈ U j → x ∈ U k →
      c k * UedaEstimate.point (turn (p k x)) =
        transition a j k x * (c j * UedaEstimate.point (turn (p j x))) := by
  have eq : classOf hu (turnEdges d) (turnEdges_closed hd) = classOf hu a ha := by
    rw [change_class] at he
    exact he
  obtain ⟨u,rfl⟩ := adjust_of_equal hu hc (turnEdges_closed hd) ha eq
  refine ⟨fun j => UedaEstimate.point (u j),fun _ => point_norm _,?_⟩
  intro j k x hj hk
  have h := adjust_compatible (turnEdges d) u j k x hj hk
  have ht : transition (turnEdges d) j k x * UedaEstimate.point (turn (p j x)) =
      UedaEstimate.point (turn (p k x)) := by
    rw [transition,turnEdges_value d hj hk,hp _ _ _ hj hk,← point_add,
      ← map_add,sub_add_cancel]
  rw [← ht,← mul_assoc,mul_comm _ (transition (turnEdges d) j k x),h]
  ring

end ANNS.ChapterIII.UedaEstimate.Cech

#print axioms ANNS.ChapterIII.UedaEstimate.Cech.turnEdges_closed
#print axioms ANNS.ChapterIII.UedaEstimate.Cech.turnEdges_value
#print axioms ANNS.ChapterIII.UedaEstimate.Cech.phase_of_turn_class
