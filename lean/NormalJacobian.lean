module

public import ANNS.ChapterI.EmbeddedBoundaryLocalStokes

/-! # The two orientations of a regular level in half-space coordinates

The first parameter is the ordinary increasing radial variable. The first
component of the target coordinates is nonnegative on the chosen side.
The derivative of that component fixes the sign of the tangential minor. -/

@[expose] public section
noncomputable section
open Filter Topology ANNS.BoxFormStokes
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 460000

namespace KT3.SerreTube.Face

inductive Side
  | inside
  | outside

/-- The outward normal in units of the increasing radial direction. -/
def Side.out : Side → ℝ
  | .inside => 1
  | .outside => -1

theorem Side.unit (s : Side) : |s.out| = 1 := by cases s <;> simp [out]

variable {n : ℕ}

def tail (n : ℕ) : Model n →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj i.succ)

def tangent (M : Model n →L[ℝ] Model n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (tail n).comp (M.comp (faceLinear n 0))

theorem det_tangent (M : Model n →L[ℝ] Model n) (a : ℝ)
    (h : ∀ w, M w 0 = a * w 0) : M.det = a * (tangent M).det := by
  simp only [ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  rw [Matrix.det_succ_row_zero,Finset.sum_eq_single (0 : Fin (n+1))]
  · have he : (LinearMap.toMatrix' M.toLinearMap).submatrix Fin.succ
        (Fin.succAbove (0 : Fin (n+1))) = LinearMap.toMatrix' (tangent M).toLinearMap := by
      ext i j
      simp only [Matrix.submatrix_apply,LinearMap.toMatrix'_apply,
        ContinuousLinearMap.coe_coe,tangent,ContinuousLinearMap.comp_apply,
        faceLinear_frame,Fin.succAbove_zero]
      rfl
    rw [he]
    simp [LinearMap.toMatrix'_apply,h]
  · intro i _ hi
    simp [LinearMap.toMatrix'_apply,h,Ne.symm hi]
  · simp

/-- The normal coordinate is the defining function times a differentiable
positive factor. This includes both a radius and its square. -/
def Defining (s : Side) (t : ℝ) (F : Model n → Model n) (x : Model n) : Prop :=
  ∃ b : Model n → ℝ, DifferentiableAt ℝ b x ∧ 0 < b x ∧
    ∀ᶠ z in 𝓝 x, F z 0 = b z * (-s.out * (z 0 - t))

theorem Defining.row {s : Side} {t : ℝ} {F : Model n → Model n} {x : Model n}
    {M : Model n →L[ℝ] Model n} (hd : HasFDerivAt F M x)
    (h : Defining s t F x) (hx : x 0 = t) :
    ∃ b : ℝ, 0 < b ∧ ∀ w, M w 0 = b * -s.out * w 0 := by
  obtain ⟨b,hb,hp,he⟩ := h
  let π : Model n →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have ha := π.hasFDerivAt.comp x hd
  have hc := hb.hasFDerivAt.mul ((π.hasFDerivAt.sub_const t).const_mul (-s.out))
  have hh := ha.unique (hc.congr_of_eventuallyEq he)
  refine ⟨b x,hp,fun w => ?_⟩
  have hw := DFunLike.congr_fun hh w
  simp [π,hx,mul_assoc] at hw ⊢
  exact hw

theorem Defining.orientation {s : Side} {t : ℝ} {F : Model n → Model n} {x : Model n}
    {M : Model n →L[ℝ] Model n} (hd : HasFDerivAt F M x)
    (h : Defining s t F x) (hx : x 0 = t)
    {ε : ℝ} (hs : |ε| = 1) (ho : 0 < ε * M.det) :
    0 < |(tangent M).det| ∧ s.out * (tangent M).det = -ε * |(tangent M).det| := by
  obtain ⟨b,hp,hb⟩ := h.row hd hx
  rw [det_tangent M _ hb] at ho
  have hh : 0 < b * (-ε * (s.out * (tangent M).det)) := by
    convert ho using 1
    ring
  have h₁ := pos_of_mul_pos_right hh hp.le
  have h₂ := abs_of_pos h₁
  rw [abs_mul,abs_neg,hs,one_mul,abs_mul,s.unit,one_mul] at h₂
  have hu : ε * ε = 1 := by rw [← sq,← sq_abs,hs,one_pow]
  refine ⟨h₂.trans_gt h₁,?_⟩
  rw [h₂,← mul_assoc,neg_mul_neg,hu,one_mul]

def Side.definer : Side → ℝ → ℝ → ℝ
  | .inside,t,r => t - r
  | .outside,t,r => r - t

theorem Side.definer_eq (s : Side) (t r : ℝ) :
    s.definer t r = -s.out * (r - t) := by cases s <;> simp [definer,out]

theorem Defining.radius {s : Side} {t : ℝ} {F : Model n → Model n} {x : Model n}
    (h : ∀ᶠ z in 𝓝 x, F z 0 = s.definer t (z 0)) : Defining s t F x := by
  refine ⟨fun _ => 1,differentiableAt_const _,one_pos,?_⟩
  filter_upwards [h] with z hz
  rw [hz,Side.definer_eq,one_mul]

theorem Defining.radius_sq {s : Side} {t : ℝ} {F : Model n → Model n} {x : Model n}
    (h : ∀ᶠ z in 𝓝 x, F z 0 = s.definer (t^2) (z 0 ^ 2))
    (hx : x 0 = t) (ht : 0 < t) : Defining s t F x := by
  have hd : DifferentiableAt ℝ (fun y : Model n => y 0) x :=
    (ContinuousLinearMap.proj 0 : Model n →L[ℝ] ℝ).differentiableAt
  refine ⟨fun y => y 0 + t,hd.add_const t,by change 0 < x 0 + t; rw [hx]; exact add_pos ht ht,?_⟩
  filter_upwards [h] with z hz
  rw [hz,Side.definer_eq]
  ring

def insert (t : ℝ) (z : Fin n → ℝ) : Model n :=
  (0 : Fin (n+1)).insertNth t z

@[simp] theorem insert_zero (t : ℝ) (z : Fin n → ℝ) : insert t z 0 = t := by
  simp [insert]

theorem insert_hasFDerivAt (t : ℝ) (z : Fin n → ℝ) :
    HasFDerivAt (insert t) (faceLinear n 0) z := by
  rw [← faceMap_fderiv n 0 t z]
  exact ((faceMap_smooth n 0 t).differentiable (by simp) z).hasFDerivAt

theorem tangent_hasFDerivAt {t : ℝ} {z : Fin n → ℝ} {F : Model n → Model n}
    {M : Model n →L[ℝ] Model n} (hd : HasFDerivAt F M (insert t z)) :
    HasFDerivAt (tail n ∘ F ∘ insert t) (tangent M) z :=
  (tail n).hasFDerivAt.comp z (hd.comp z (insert_hasFDerivAt t z))

end KT3.SerreTube.Face

#print axioms KT3.SerreTube.Face.det_tangent
#print axioms KT3.SerreTube.Face.Defining.row
#print axioms KT3.SerreTube.Face.Defining.orientation
#print axioms KT3.SerreTube.Face.Defining.radius_sq
#print axioms KT3.SerreTube.Face.tangent_hasFDerivAt
