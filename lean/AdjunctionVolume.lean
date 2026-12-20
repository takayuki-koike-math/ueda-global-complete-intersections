module

public import ANNS.ChapterIII.AdjunctionGradient
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # A normal vector followed by an immersed tangent frame in any dimension -/

@[expose] public section
noncomputable section
open Set Filter Function Matrix
open scoped Topology Classical Matrix
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.Volume
open ANNS.ChapterIII.ComplexTangent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 490000
set_option maxRecDepth 5200

variable {n : ℕ}

abbrev FrameMap (n : ℕ) := H n →L[ℂ] H (n+1)
abbrev Row (n : ℕ) := H (n+1) →L[ℂ] ℂ
def columns (w : H (n+1)) (t : FrameMap n) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j => Fin.cases (w i) (fun k => t (Pi.single k 1) i) j

theorem eval (w : H (n+1)) (t : FrameMap n) (a : H (n+1)) :
    columns w t *ᵥ a = a 0 • w + t (fun i => a i.succ) := by
  have he : (fun i : Fin n => a i.succ) = ∑ j : Fin n, a j.succ • (Pi.single j (1 : ℂ)) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he,map_sum]
  funext i
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,columns,Finset.sum_apply,mul_comm]

variable {t t' : FrameMap n} {l l' : Row n} {w v : H (n+1)}

theorem normal (h : ∀ x, l (t x) = 0) (a : H (n+1)) :
    l (columns w t *ᵥ a) = a 0 * l w := by
  rw [eval,map_add,map_smul,h,add_zero,smul_eq_mul]

theorem basis (h : ∀ x, l (t x) = 0) (hw : l w ≠ 0) (ht : Injective t) :
    IsUnit (columns w t) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b he
  have hn : a 0 = b 0 := mul_right_cancel₀ hw (by
    rw [← normal h, ← normal h,he])
  rw [eval,eval,hn] at he
  have hh := ht (add_left_cancel he)
  funext i
  exact Fin.cases hn (fun j => congrFun hh j) i

def block (c : H (n+1)) (B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j => Fin.cases (c i) (fun k => Fin.cases 0 (fun m => B m k) i) j

theorem block_det (c : H (n+1)) (B : Matrix (Fin n) (Fin n) ℂ) :
    (block c B).det = c 0 * B.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [block,Matrix.submatrix]
  exact Or.inl rfl

def ratio (l : Row n) (t : FrameMap n) (w : H (n+1)) : ℂ := (columns w t).det / l w

theorem ratio_ne (h : ∀ x, l (t x) = 0) (hw : l w ≠ 0) (ht : Injective t) :
    ratio l t w ≠ 0 :=
  div_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp (basis h hw ht)).ne_zero hw

theorem change (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (u : ℂ) (hc : ∀ x, A *ᵥ t x = t' (B *ᵥ x))
    (hd : l' (A *ᵥ w) = u * l w)
    (ha : ∀ x, l' (t' x) = 0) (ht : Injective t') (hw : l w ≠ 0) (hv : l' v ≠ 0) :
    A.det * ratio l t w = u * (ratio l' t' v * B.det) := by
  obtain ⟨c,hc'⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (basis ha hv ht) (A *ᵥ w)
  have hn : c 0 * l' v = u * l w := by rw [← normal ha, hc',hd]
  have he : A * columns w t = columns v t' * block c B := by
    ext i j
    cases j using Fin.cases with
    | zero => exact congrFun hc'.symm i
    | succ j =>
      have eq := eval v t' (fun k => block c B k j.succ)
      have e : B *ᵥ Pi.single j 1 = fun k => B k j := by
        funext i
        simp [Matrix.mulVec,dotProduct,Pi.single_apply]
      have := hc (Pi.single j 1)
      rw [e] at this
      change _ = (0:ℂ) • v + t' (fun k => B k j) at eq
      rw [zero_smul,zero_add] at eq
      exact congrFun (this.trans eq.symm) i
  have hdet := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_mul,block_det] at hdet
  unfold ratio
  field_simp
  linear_combination l' v * hdet + (columns v t').det * B.det * hn

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.Volume
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.Volume.ratio_ne
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.Volume.change
