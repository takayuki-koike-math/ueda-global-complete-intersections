import ANNS.ChapterIII.ColumnCoordinates
import ANNS.ChapterIII.DisplayCocycle

/-! # Fiber coordinate changes for forms of bidegree (p,q)

The first display is the receiving frame. Pull back exterior forms by the
holomorphic coordinate Jacobian and apply the bundle transition matrix.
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

/-- Change the fiber in the full exterior algebra before selecting a bidegree. -/
def pull (x : X) (w : Fin s → Bidegree.Alg b.dim) (i : Fin s) : Bidegree.Alg a.dim :=
  ∑ l, a.coefficient b i l x •
    Bidegree.back (Jacobian.hol (a.coords b) (a.e x)) (w l)

def changeMap (x : X) : (Fin t → ℂ) →L[ℂ] (Fin r → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v k => coord (σ.symm k) (pull a b x (vector (v ∘ τ)))
    map_add' := by
      intro v w
      funext k
      have h : pull a b x (vector ((v + w) ∘ τ)) =
          pull a b x (vector (v ∘ τ)) + pull a b x (vector (w ∘ τ)) := by
        funext i
        simp only [pull,vector,Function.comp_apply,Pi.add_apply,add_smul,
          Finset.sum_add_distrib,map_add,smul_add]
      rw [h,map_add]
      rfl
    map_smul' := by
      intro z v
      funext k
      have h : pull a b x (vector ((z • v) ∘ τ)) = z • pull a b x (vector (v ∘ τ)) := by
        funext i
        simp only [pull,vector,Function.comp_apply,Pi.smul_apply,smul_eq_mul,
          mul_smul,← Finset.smul_sum,map_smul]
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
      rw [h,map_smul]
      rfl
  }

theorem changeMap_apply (x : X) (v : Fin t → ℂ) (k : Fin r) :
    changeMap a b σ τ x v k =
      coord (σ.symm k) (fun i => ∑ l, a.coefficient b i l x •
        Bidegree.back (Jacobian.hol (a.coords b) (a.e x)) (vector (v ∘ τ) l)) := rfl

end
end KT3.FrameTransition
#print axioms KT3.FrameTransition.changeMap_apply
