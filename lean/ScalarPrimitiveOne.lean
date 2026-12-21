import MixedHolomorphic
import ANNS.ChapterIII.EvaluateDc

/-! # Determine a form of bidegree (0,1) by testing on coordinate vectors -/
namespace KT3.HodgeGauge
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open Bidegree Bidegree.FiberHodge ExteriorAlgebra Matrix
open ANNS.ScalarExteriorProduct
open scoped ComplexConjugate Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 850000

variable {n : ℕ}

private theorem anti_ind {P : Alg n → Prop}
    (base : ∀ j, P (basisGen .anti j)) (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b))
    (scale : ∀ (z : ℂ) a, P a → P (z • a)) {a : Alg n} (h : ofType 0 1 a) : P a := by
  refine type_induction P ?_ zero add scale h
  intro J K
  rw [blade,← monomial_basis,monomial,word_zero .hol,one_mul,word,
    ιMulti_succ_apply,ιMulti_zero_apply,mul_one,Function.comp_apply,selector_row,Pi.basisFun_apply]
  exact base _

theorem anti_recover {a : Alg n} (h : ofType 0 1 a) :
    (∑ j : Fin n, realizeOne (Pi.single j 1) a • basisGen .anti j) = a := by
  refine anti_ind (P := fun a => (∑ j : Fin n, realizeOne (Pi.single j 1) a • basisGen .anti j) = a)
    ?_ ?_ ?_ ?_ h
  · intro k
    simp [realizeOne_anti,Pi.single_apply,ite_smul]
  · simp
  · intro a b ha hb
    simp only [map_add,add_smul,Finset.sum_add_distrib,ha,hb]
  · intro z a ha
    simp only [map_smul,smul_assoc,← Finset.smul_sum,ha]

theorem anti_realize {a : Alg n} (h : ofType 0 1 a) (v : H n) :
    realizeOne v a = Frame.realize 1 a (fun _ => v) := by
  refine anti_ind (P := fun a => realizeOne v a = Frame.realize 1 a (fun _ => v))
    ?_ ?_ ?_ ?_ h
  · intro k
    rw [realizeOne_anti,basisGen,gen]
    have h₁ : Frame.realize 1 (ι ℂ (letter .anti (Pi.single k 1))) (fun _ => v) =
        Frame.evalOne v (letter .anti (Pi.single k 1)) :=
      SerreTube.readAlt_one (ContinuousLinearEquiv.refl ℝ (H n)) _ _
    rw [h₁,Frame.anti]
    simp [dotProduct,Pi.single_apply]
  · simp
  · intro a b ha hb
    rw [map_add,map_add,ContinuousAlternatingMap.add_apply,ha,hb]
  · intro z a ha
    rw [map_smul,map_smul,ContinuousAlternatingMap.smul_apply,ha]

end
end KT3.HodgeGauge

#print axioms KT3.HodgeGauge.anti_recover
#print axioms KT3.HodgeGauge.anti_realize
