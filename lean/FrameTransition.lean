import FrameTransitionMap
import LocalWedgeExact

/-! # Fiber identities on double and triple overlaps

The ANNS cocycle for the bundle and the Jacobian cocycle act in the
same order after pullback. The fixed-bidegree slot expansion loses no
components, so the resulting rectangular maps are inverses on overlaps.
-/
open CategoryTheory TopologicalSpace Bundle Set
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Hodge Hodge.DisplayProbe
open Bidegree Bidegree.FiberHodge Bidegree.WithFrame ComplexTangent
open scoped Classical TensorProduct

namespace KT3.FrameTransition
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X : Type} [TopologicalSpace X]
    {A : Atlas X} {s : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H s) V)]
    {P : Presentation A V s}
    {p q r t u : ℕ} (a b c : P.Display)
    (σ : Slot a.dim s p q ≃ Fin r) (τ : Slot b.dim s p q ≃ Fin t)
    (ρ : Slot c.dim s p q ≃ Fin u)

theorem pull_self {x : X} (ha : x ∈ a.base) (w : Fin s → Bidegree.Alg a.dim) :
    pull a a x w = w := by
  funext i
  simp only [pull,a.coords_self ha,back_one,Display.coefficient,a.frame.read_write (a.valid ha)]
  simp [Pi.single_apply]

theorem pull_comp {x : X} (ha : x ∈ a.base) (hb : x ∈ b.base) (hc : x ∈ c.base)
    (w : Fin s → Bidegree.Alg c.dim) :
    pull a b x (pull b c x w) = pull a c x w := by
  funext i
  have e : Jacobian.hol (a.coords c) (a.e x) =
      Jacobian.hol (b.coords c) (b.e x) * Jacobian.hol (a.coords b) (a.e x) :=
    Tangent.jacobian_cocycle a.admitted b.admitted c.admitted (a.source ha)
      (b.source hb) (c.source hc)
  simp only [pull,e,map_sum,map_smul,back_mul,Finset.smul_sum,
    smul_smul,a.coefficient_comp b c hb,Finset.sum_smul]
  exact Finset.sum_comm

theorem changeMap_vector_eq (x : X) (v : Fin t → ℂ) :
    vector (changeMap a b σ τ x v ∘ σ) = pull a b x (vector (v ∘ τ)) := by
  have he : changeMap a b σ τ x v ∘ σ =
      fun k => coord k (pull a b x (vector (v ∘ τ))) := by
    funext k
    rw [Function.comp_apply,changeMap_apply,σ.symm_apply_apply]
    rfl
  rw [he]
  apply Hodge.DisplayProbe.expand
  intro i
  unfold pull
  apply Finset.sum_induction _ _ (fun _ _ => type_add) type_zero
  intro l _
  exact type_smul _ (back_type _ (LocalDbar.vector_degree _ l))

theorem changeMap_vector (x : X) (v : Fin t → ℂ) (i : Fin s) :
    vector (changeMap a b σ τ x v ∘ σ) i =
      ∑ l, a.coefficient b i l x •
        Bidegree.back (Jacobian.hol (a.coords b) (a.e x)) (vector (v ∘ τ) l) :=
  congrFun (changeMap_vector_eq a b σ τ x v) i

variable {x : X} (ha : x ∈ a.base) (hb : x ∈ b.base) (hc : x ∈ c.base)

include ha in
theorem changeMap_self (v : Fin r → ℂ) : changeMap a a σ σ x v = v := by
  funext k
  change coord (σ.symm k) (pull a a x (vector (v ∘ σ))) = _
  rw [pull_self _ ha,coord_vector,Function.comp_apply,σ.apply_symm_apply]

include ha hb hc in
theorem changeMap_comp (v : Fin u → ℂ) :
    changeMap a b σ τ x (changeMap b c τ ρ x v) = changeMap a c σ ρ x v := by
  funext k
  change coord (σ.symm k) (pull a b x (vector (changeMap b c τ ρ x v ∘ τ))) =
      coord (σ.symm k) (pull a c x (vector (v ∘ ρ)))
  rw [changeMap_vector_eq,pull_comp a b c ha hb hc]

def equiv (ha : x ∈ a.base) (hb : x ∈ b.base) : (Fin t → ℂ) ≃L[ℂ] (Fin r → ℂ) where
  toLinearMap := (changeMap a b σ τ x).toLinearMap
  invFun := changeMap b a τ σ x
  left_inv v := (changeMap_comp b a b τ σ τ hb ha hb v).trans (changeMap_self b τ hb v)
  right_inv v := (changeMap_comp a b a σ τ σ ha hb ha v).trans (changeMap_self a σ ha v)
  continuous_toFun := (changeMap a b σ τ x).continuous
  continuous_invFun := (changeMap b a τ σ x).continuous

end
end KT3.FrameTransition
#print axioms KT3.FrameTransition.changeMap_vector
#print axioms KT3.FrameTransition.changeMap_self
#print axioms KT3.FrameTransition.changeMap_comp
#print axioms KT3.FrameTransition.equiv
