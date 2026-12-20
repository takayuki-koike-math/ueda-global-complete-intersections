import ExteriorDolbeault

/-! # Reading the simple pole by contraction in a transverse direction

A top holomorphic numerator is annihilated by exterior multiplication
by a holomorphic differential. Inserting any transverse real vector
therefore gives an explicit quotient by that differential. -/

namespace KT3.SerreTube
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ChapterIII ANNS.ChapterIII.Bidegree ANNS.ChapterIII.ComplexGeometry
open HolBundle KT3.CanonicalDual TopologicalSpace
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 190000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

def insertVector (η : Form E (n+1)) (e : E) : Form E n :=
  (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E)
    (F := ℂ) (n := n)).toContinuousLinearMap η e

theorem insertVector_apply (η : Form E (n+1)) (e : E) (v : Fin n → E) :
    insertVector η e v = η (Matrix.vecCons e v) := rfl

def normalQuotient (dw : Form E 1) (η : Form E (n+1)) (e : E) : Form E n :=
  (oneToLinear dw e)⁻¹ • insertVector η e

variable [FiniteDimensional ℝ E]

theorem insert_left (dw : Form E 1) (η : Form E (n+1)) (e : E) :
    insertVector (left dw η) e =
      (oneToLinear dw e) • η - left dw (insertVector η e) := by
  ext v
  have hz : (0 : Fin (n+1+1)).removeNth (Matrix.vecCons e v) = v := rfl
  have ht (i : Fin (n+1)) :
      i.succ.removeNth (Matrix.vecCons e v) = Matrix.vecCons e (i.removeNth v) :=
    Fin.cons_comp_succ_succAbove e v i
  rw [insertVector_apply, Normal.left_sum, Fin.sum_univ_succ, Fin.val_zero,
    pow_zero, one_mul, Matrix.cons_val_zero, hz, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, Normal.left_sum,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  apply congrArg ((oneToLinear dw e * η v) + ·)
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.val_succ,pow_succ,Matrix.cons_val_succ,ht,insertVector_apply]
  ring

theorem factor_normal (dw : Form E 1) (η : Form E (n+1)) (e : E)
    (he : oneToLinear dw e ≠ 0) (h : left dw η = 0) :
    η = left dw (normalQuotient dw η e) := by
  have hh := insert_left dw η e
  rw [h,show insertVector (0 : Form E (n+1+1)) e = 0 from by ext; rfl] at hh
  rw [normalQuotient,left_smul_form, ← sub_eq_zero.mp hh.symm,inv_smul_smul₀ he]

/-- On vectors tangent to the divisor the quotient is independent of the
choice of transverse vector, including the normalization of that vector. -/
theorem quotient_horizontal (dw : Form E 1) (η : Form E (n+1)) (e f : E)
    (he : oneToLinear dw e ≠ 0) (hf : oneToLinear dw f ≠ 0) (h : left dw η = 0)
    (v : Fin n → E) (hv : ∀ i, oneToLinear dw (v i) = 0) :
    normalQuotient dw η e v = normalQuotient dw η f v := by
  have hz : (0 : Fin (n+1)).removeNth (Matrix.vecCons e v) = v := rfl
  conv_lhs => unfold normalQuotient
  rw [ContinuousAlternatingMap.smul_apply, insertVector_apply]
  conv_lhs => rhs; rw [factor_normal dw η f hf h]
  rw [Normal.left_sum,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,
    Matrix.cons_val_zero,hz]
  simp only [Matrix.cons_val_succ,hv,zero_mul,mul_zero,Finset.sum_const_zero,
    add_zero,smul_eq_mul,inv_mul_cancel_left₀ he]

namespace DisplayRead.Chart

variable {X : TopCat.{0}} {A : Atlas X} {q : ℕ} {b : A.Pure (q+1+1)}
    {V B : Object A 1} {x : X} {S : Opens X} {z : E}
    {D : DisplayRead V E x} (C : D.Chart z)
    (e : (dualPresentation B).Frame S) (h : D.a.val.base ≤ S) (f : A.Ring S)
    (a : (dualPresentation B).Form ⊤ (q+1+1) q)

include b in
theorem numerator_factor (dw : Form E 1)
    (hw : dw = dc (D.equation f ∘ C.φ) z)
    (v : E) (hv : oneToLinear dw v ≠ 0) :
    C.numerator e h a z = left dw (normalQuotient dw (C.numerator e h a z) v) := by
  apply factor_normal _ _ _ hv
  obtain ⟨s,hs,es⟩ := C.denominator_hol f h
  obtain ⟨r,hr,er⟩ := C.numerator_top (b := b) e h a
  rw [hw,es,er]
  exact readAlt_top D.L hr hs

end DisplayRead.Chart
end
end KT3.SerreTube

#print axioms KT3.SerreTube.insert_left
#print axioms KT3.SerreTube.factor_normal
#print axioms KT3.SerreTube.quotient_horizontal
#print axioms KT3.SerreTube.DisplayRead.Chart.numerator_factor
