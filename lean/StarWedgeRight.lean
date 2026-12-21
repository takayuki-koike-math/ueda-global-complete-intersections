import ANNS.ChapterIII.WedgeAdjoint
import ANNS.ChapterIII.StarHodgeTransfer

/-! # Right wedge by the conjugate of a scalar form on a bundle -/
open CategoryTheory TopologicalSpace Matrix
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation ComplexTangent
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection

namespace ANNS.ChapterIII.StarWedge
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 240000

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (H r) V)]
    {P : Presentation A V r}
    {U : Opens X}

    (α : P.BaseForm U) (u : P.MixedForm U)

def right : P.MixedForm U :=
  ⟨fun j i => u.val j i * cbar j.val.domain (α.val j),by
    intro j k hj hk h
    funext i
    change u.val ⟨j,hj⟩ i * cbar j.domain (α.val ⟨j,hj⟩) =
      j.transform k h (fun l => u.val ⟨k,hk⟩ l * cbar k.domain (α.val ⟨k,hk⟩)) i
    rw [α.change j k hj hk h,P.mixed_change u j k hj hk h,
      j.transition_eq k h,j.transition_eq k h]
    simp only [mulVec,dotProduct,pullC_apply,map_mul,pull_bar,Finset.sum_mul,mul_assoc]⟩

theorem right_val (j : P.Inside U) (i : Fin r) :
    (right α u).val j i = u.val j i * cbar j.val.domain (α.val j) := rfl

theorem right_degree (hα : ∀ j, α.val j ∈ degree j.val.domain 0 1)
    {p q : ℕ} (hu : P.ofDegree p q u.val) :
    P.ofDegree (p+1) q (right α u).val := by
  intro j hj i
  exact wedge_degree (hu j hj i) (cbar_degree (hα ⟨j,hj⟩))

end
end ANNS.ChapterIII.StarWedge
#print axioms ANNS.ChapterIII.StarWedge.right
#print axioms ANNS.ChapterIII.StarWedge.right_val
#print axioms ANNS.ChapterIII.StarWedge.right_degree
