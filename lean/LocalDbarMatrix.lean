import LocalDbarFirst
import ANNS.ChapterIII.ColumnCoordinates

/-! # Exterior multiplication matrices of the untwisted Dolbeault differential -/
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.Hodge ANNS.EllipticLocal ANNS.CoordinatePDE
open scoped ContDiff Classical Topology
open Complex Filter Set

noncomputable section
namespace KT3.LocalDbar
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7500
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536


open HolBundle HolBundle.Presentation Hodge.DisplayProbe
open Bidegree Bidegree.FiberHodge Positivity

variable {m n s a b t u : ℕ}

def entry (i : Slot m s a b) : Alg m →ₗ[ℂ] ℂ :=
  (exteriorBasis m).coord (code i.2.1 i.2.2)

variable (Φ : Chart n ≃L[ℝ] H m)
    (σ : Slot m s a b ≃ Fin t) (τ : Slot m s a (b+1) ≃ Fin u)

/-- The matrix of left multiplication by d z̄ⱼ in arbitrary slot enumerations. -/
def mult (j : Fin m) : System.Map t u :=
  LinearMap.toContinuousLinearMap {
    toFun := fun v k => (afterLetter (entry (τ.symm k)) .anti j)
      (vector (v ∘ σ) (τ.symm k).1)
    map_add' := by
      intro v w
      funext k
      simp only [vector, Function.comp_apply, Pi.add_apply, add_smul, Finset.sum_add_distrib,
        map_add]
    map_smul' := by
      intro c v
      funext k
      simp only [vector, Function.comp_apply, Pi.smul_apply, smul_eq_mul, mul_smul,
        ← Finset.smul_sum, map_smul, RingHom.id_apply]
  }

def base : System n t u 1 := first Φ (mult σ τ)

theorem smooth {U : Set (Chart n)} : (base Φ σ τ).Smooth U := first_smooth _ _

end KT3.LocalDbar
end
#print axioms KT3.LocalDbar.mult
#print axioms KT3.LocalDbar.smooth
