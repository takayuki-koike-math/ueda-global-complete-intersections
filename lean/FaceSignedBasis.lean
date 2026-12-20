module

public import NormalJacobian

/-! # Normalizing the base and orienting the angular argument separately -/

@[expose] public section
noncomputable section
open ANNS.BoxFormStokes
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 460000

namespace KT3.SerreTube.Face

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Only the angular vector changes sign. -/
def orient (s : Side) (v : Fin (n+1) → E) (k : Fin (n+1)) :=
  if k = 0 then s.out • v k else v k

theorem orient_inside (v : Fin (n+1) → E) : orient .inside v = v := by
  funext k
  simp [orient,Side.out]

theorem orient_outside (a : E) (h : Fin n → E) :
    orient .outside (Matrix.vecCons a h) = Matrix.vecCons (-a) h := by
  funext k
  cases k using Fin.cases <;> simp [orient,Side.out]

/-- The base has n coordinates. When n = 0 the only possible vector is
the angular one, so it carries the normalization in that case. -/
def scale (n : ℕ) (s : Side) (h : ℝ) : Fin (n+1) → ℝ :=
  Fin.cases (s.out * (if n = 0 then h⁻¹ else 1))
    (fun i => if i.val = 0 then h⁻¹ else 1)

def moving (n : ℕ) (s : Side) (h : ℝ) : Model n →ₗ[ℝ] Model n :=
  Matrix.toLin' (Matrix.diagonal (scale n s h))

theorem det_moving (n : ℕ) (s : Side) (h : ℝ) :
    (moving n s h).det = s.out / h := by
  rw [moving,LinearMap.det_toLin',Matrix.det_diagonal]
  cases n with
  | zero => simp [scale,div_eq_mul_inv]
  | succ n =>
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ]
    simp only [scale,Fin.cases_succ]
    simp [div_eq_mul_inv]

theorem moving_apply (s : Side) (h : ℝ) (k : Fin (n+1)) :
    moving n s h (Pi.basisFun ℝ _ k) = scale n s h k • Pi.basisFun ℝ _ k := by
  rw [moving,Pi.basisFun_apply,Matrix.toLin'_apply,Matrix.mulVec_single_one]
  funext i
  by_cases he : i = k
  · subst i
    simp
  simp [he]

theorem moving_angle (h : ℝ) (hn : 0 < n) :
    moving n .inside h (Pi.basisFun ℝ _ 0) = Pi.basisFun ℝ _ 0 := by
  rw [moving_apply]
  simp [scale,Side.out,hn.ne']

theorem moving_base (h : ℝ) (k : Fin n) :
    moving n .inside h (Pi.basisFun ℝ _ k.succ) =
      (if k.val = 0 then h⁻¹ else 1) • Pi.basisFun ℝ _ k.succ := by
  rw [moving_apply]
  rfl

theorem orient_moving (s : Side) (h : ℝ) (L : Model n →L[ℝ] E)
    (v : Fin (n+1) → E) (hv : ∀ k, v k = L (moving n .inside h (Pi.basisFun ℝ _ k))) :
    ∀ k, orient s v k = L (moving n s h (Pi.basisFun ℝ _ k)) := by
  intro k
  simp only [orient,hv,moving_apply]
  cases k using Fin.cases <;> simp [scale,Side.out,mul_smul]
  split_ifs <;> simp only [map_smul]

end KT3.SerreTube.Face

#print axioms KT3.SerreTube.Face.det_moving
#print axioms KT3.SerreTube.Face.moving_angle
#print axioms KT3.SerreTube.Face.moving_base
#print axioms KT3.SerreTube.Face.orient_moving
