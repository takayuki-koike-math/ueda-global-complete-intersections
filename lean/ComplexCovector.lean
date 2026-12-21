import ANNS.ChapterIII.EvaluateDc
import ANNS.ChapterIII.BladeBidegree
import ANNS.ChapterIII.FrameNaturality

/-! # Reading holomorphic exterior letters as complex covectors -/
namespace KT3.Covectors
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open Bidegree Bidegree.FiberHodge ExteriorAlgebra Matrix
open scoped ComplexConjugate Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 850000

variable {n : ℕ}

private theorem hol_ind {P : Alg n → Prop}
    (base : ∀ j, P (basisGen .hol j)) (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b))
    (scale : ∀ (z : ℂ) a, P a → P (z • a)) {a : Alg n} (h : ofType 1 0 a) : P a := by
  refine type_induction P ?_ zero add scale h
  intro J K
  rw [blade,← monomial_basis,monomial,word_zero .anti,mul_one,word,
    ιMulti_succ_apply,ιMulti_zero_apply,mul_one,Function.comp_apply,selector_row,Pi.basisFun_apply]
  exact base _

theorem hol_recover {a : Alg n} (h : ofType 1 0 a) :
    (∑ j : Fin n, realizeOne (Pi.single j 1) a • basisGen .hol j) = a := by
  refine hol_ind (P := fun a => (∑ j : Fin n, realizeOne (Pi.single j 1) a • basisGen .hol j) = a)
    ?_ ?_ ?_ ?_ h
  · intro k
    simp [realizeOne_hol,Pi.single_apply,ite_smul]
  · simp
  · intro a b ha hb
    simp only [map_add,add_smul,Finset.sum_add_distrib,ha,hb]
  · intro z a ha
    simp only [map_smul,smul_assoc,← Finset.smul_sum,ha]

def read : Alg n →ₗ[ℂ] (H n →L[ℂ] ℂ) where
  toFun a := ∑ j : Fin n, realizeOne (Pi.single j 1) a •
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j)
  map_add' _ _ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_add]
      ext v
      simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,add_mul]
  map_smul' _ _ := by simp only [map_smul,smul_assoc,Finset.smul_sum,RingHom.id_apply]

theorem basis (j : Fin n) (w : H n) :
    Frame.realize 1 (basisGen .hol j) (fun _ => w) = w j := by
  let u := letter .hol (Pi.single j 1)
  have le : ExteriorAlgebra.ιMulti ℂ 1 (fun _ => u) = basisGen .hol j := by
    rw [ExteriorAlgebra.ιMulti_succ_apply,ExteriorAlgebra.ιMulti_zero_apply,mul_one]
    rfl
  rw [← le,Frame.realize_apply,Frame.evaluate_det,Matrix.det_fin_one]
  change Frame.evalOne w (letter .hol (Pi.single j 1)) = _
  rw [Frame.hol]
  simp [dotProduct,Pi.single_apply]

theorem read_realize {a : Alg n} (ha : ofType 1 0 a) (w : H n) :
    read a w = Frame.realize 1 a (fun _ => w) := by
  conv => rhs; rw [← hol_recover ha]
  simp only [read,LinearMap.coe_mk,AddHom.coe_mk,_root_.sum_apply,
    _root_.smul_apply,ContinuousLinearMap.proj_apply,map_sum,map_smul,
    ContinuousAlternatingMap.sum_apply,ContinuousAlternatingMap.smul_apply,basis]

theorem read_zero {a : Alg n} (ha : ofType 1 0 a) (h : read a = 0) : a = 0 := by
  have hz (i : Fin n) : realizeOne (Pi.single i 1) a = 0 := by
    have hh := DFunLike.congr_fun h (Pi.single i 1)
    simpa [read,_root_.sum_apply,Pi.single_apply] using hh
  rw [← hol_recover ha]
  simp only [hz,zero_smul,Finset.sum_const_zero]

theorem read_pull {m : ℕ} {a : Alg n} {b : Alg m} (ha : ofType 1 0 a) (hb : ofType 1 0 b)
    (L : H m →L[ℂ] H n) (h : b = back (LinearMap.toMatrix' L.toLinearMap) a) :
    read b = (read a).comp L := by
  ext v
  rw [ContinuousLinearMap.comp_apply,read_realize ha,read_realize hb,h]
  exact (Frame.realize_pull L (fun _ => v) a).symm

end
end KT3.Covectors
#print axioms KT3.Covectors.hol_recover
#print axioms KT3.Covectors.read_realize
#print axioms KT3.Covectors.read_zero
#print axioms KT3.Covectors.read_pull
