module

public import ANNS.ChapterIII.CanonicalBlade
public import ANNS.ChapterIII.FrameRealization
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Dividing a holomorphic volume element by a nonzero first covector

The first row stays in place throughout. Restricting the exterior product
of the remaining rows gives the determinant of their pullbacks.
-/

@[expose] public section
noncomputable section
namespace ANNS.ChapterIII.Bidegree.NormalWord
open ComplexTangent Matrix WithFrame FiberHodge
open scoped Matrix Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 420000
set_option maxRecDepth 5400

variable {n d : ℕ}

abbrev Covector (n : ℕ) := H n →L[ℂ] ℂ
abbrev volumeWord (n : ℕ) := monomial (fullIndex n) (emptyIndex n)

def coeffs (l : Covector n) : H n := fun j => l (Pi.single j 1)

theorem coeffs_apply (l : Covector n) (x : H n) : coeffs l ⬝ᵥ x = l x := by
  have he : ∑ j : Fin n, x j • (Pi.single j (1:ℂ)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have ht := congrArg l he
  rw [map_sum] at ht
  simpa only [map_smul,smul_eq_mul,mul_comm,coeffs,dotProduct] using ht

theorem volume_eq (n : ℕ) : volumeWord n = dzStar n := by
  rw [volumeWord,monomial_basis]
  exact canonical_blade _ _

def normal (l : Covector n) : Alg n := gen .hol (coeffs l)

private theorem normal_eq (l : Covector n) :
    normal l = word .hol (Fin.cons (coeffs l) (0 : Fin 0 → H n)) := by
  rw [word_succ,word_zero,mul_one]
  rfl

theorem normal_type (l : Covector n) : ofType 1 0 (normal l) := by
  rw [normal_eq]
  have h := pure_mem (1 : ℂ) (Fin.cons (coeffs l) (0 : Fin 0 → H n)) (0 : Fin 0 → H n)
  rw [word_zero,mul_one] at h
  exact h

theorem realize_normal (l : Covector n) (v : Fin 1 → H n) :
    Frame.realize 1 (normal l) v = l (v 0) := by
  rw [Frame.realize_apply,normal_eq,word,Frame.evaluate_det,Matrix.det_fin_one,Matrix.of_apply,
    Function.comp_apply,Frame.hol,Fin.cons_zero,coeffs_apply]

variable (l : Covector (d+1)) (α : Fin d → Covector (d+1)) (t : H d →L[ℂ] H (d+1))

def rows : Matrix (Fin (d+1)) (Fin (d+1)) ℂ :=
  Matrix.of fun i j => (Fin.cases (motive := fun _ => Covector (d+1)) l α i) (Pi.single j 1)

def restricted : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => α i (t (Pi.single j 1))

def tangent : Matrix (Fin (d+1)) (Fin d) ℂ :=
  Matrix.of fun i j => t (Pi.single j 1) i

theorem tangent_eq : tangent t = LinearMap.toMatrix' t.toLinearMap := by
  ext i j
  exact (LinearMap.toMatrix'_apply _ _ _).symm

def restrictedMatrix (T : Matrix (Fin (d+1)) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j => α i (fun k => T k j)

def tail : Alg (d+1) := word .hol (fun i => coeffs (α i))

theorem rows_apply (x : H (d+1)) :
    rows l α *ᵥ x = fun i => (Fin.cases (motive := fun _ => Covector (d+1)) l α i) x :=
  funext fun _ => coeffs_apply _ x

theorem normal_first :
    normal l * tail α = (rows l α).det • volumeWord (d+1) := by
  have he : (rows l α).row = Fin.cons (coeffs l) (fun i => coeffs (α i)) := by
    funext i
    cases i using Fin.cases with
    | zero => rw [Fin.cons_zero]; rfl
    | succ j => rw [Fin.cons_succ]; rfl
  rw [normal,tail,← word_succ,← he,word_det,volume_eq]
  rfl

theorem back_tail_matrix (T : Matrix (Fin (d+1)) (Fin d) ℂ) :
    back T (tail α) = (restrictedMatrix α T).det • volumeWord d := by
  have he : (fun i => coeffs (α i) ᵥ* T) = (restrictedMatrix α T).row := by
    funext i j
    exact coeffs_apply (α i) (fun k => T k j)
  rw [tail,back_word]
  change word .hol (fun i => coeffs (α i) ᵥ* T) = _
  rw [he,word_det,volume_eq]
  rfl

theorem back_tail :
    back (tangent t) (tail α) = (restricted α t).det • volumeWord d :=
  back_tail_matrix α (tangent t)

theorem exists_rows (hl : l ≠ 0) : ∃ α, (rows l α).det ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, coeffs l i ≠ 0 := by
    by_contra! h
    apply hl
    ext x
    rw [← coeffs_apply,show coeffs l = 0 from funext h,zero_dotProduct]
    rfl
  let a : Fin d → Covector (d+1) := fun j => ContinuousLinearMap.proj (i.succAbove j)
  refine ⟨a,IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp ?_))⟩
  intro x y h
  rw [rows_apply,rows_apply] at h
  have he : x-y = (x i - y i) • (Pi.single i (1 : ℂ)) := by
    funext k
    by_cases hk : k = i
    · subst k; simp
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hk
    have hh : x (i.succAbove j) = y (i.succAbove j) := congrFun h j.succ
    rw [Pi.sub_apply,hh,sub_self,Pi.smul_apply,Pi.single_eq_of_ne hk,smul_zero]
  have hc : l x = l y := congrFun h 0
  have hz := congrArg l he
  rw [map_sub,hc,sub_self,map_smul,smul_eq_mul] at hz
  have hxy := (mul_eq_zero.mp hz.symm).resolve_right hi
  exact sub_eq_zero.mp (he.trans (by rw [hxy,zero_smul]))

theorem normalized_matrix (T : Matrix (Fin (d+1)) (Fin d) ℂ) (hdet : (rows l α).det ≠ 0) :
    ∃ γ : Alg (d+1), volumeWord (d+1) = normal l * γ ∧
      back T γ = ((restrictedMatrix α T).det * (rows l α).det⁻¹) • volumeWord d := by
  refine ⟨(rows l α).det⁻¹ • tail α,?_,?_⟩
  · rw [mul_smul_comm,normal_first,inv_smul_smul₀ hdet]
  · rw [map_smul,back_tail_matrix,smul_smul,mul_comm]

theorem normalized (hdet : (rows l α).det ≠ 0) :
    ∃ γ : Alg (d+1), volumeWord (d+1) = normal l * γ ∧
      back (tangent t) γ =
        ((restricted α t).det * (rows l α).det⁻¹) • volumeWord d :=
  normalized_matrix l α (tangent t) hdet

end ANNS.ChapterIII.Bidegree.NormalWord
#print axioms ANNS.ChapterIII.Bidegree.NormalWord.normal_type
#print axioms ANNS.ChapterIII.Bidegree.NormalWord.realize_normal
#print axioms ANNS.ChapterIII.Bidegree.NormalWord.normal_first
#print axioms ANNS.ChapterIII.Bidegree.NormalWord.back_tail
#print axioms ANNS.ChapterIII.Bidegree.NormalWord.exists_rows
#print axioms ANNS.ChapterIII.Bidegree.NormalWord.normalized
#print axioms ANNS.ChapterIII.Bidegree.NormalWord.tangent_eq
#print axioms ANNS.ChapterIII.Bidegree.NormalWord.back_tail_matrix
#print axioms ANNS.ChapterIII.Bidegree.NormalWord.normalized_matrix