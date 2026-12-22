import ANNS.ChapterIII.BlowupHypersurface
import ANNS.ChapterIII.HolomorphicJacobian

/-! # The Jacobian in every affine chart of the exceptional projective space

The first n coordinates parametrize the direction and the last is the
normal coordinate. Expansion in the pivot row records the permutation sign.
-/

open CategoryTheory TopologicalSpace Filter
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open PointBlowup
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7700
set_option maxHeartbeats 680000
set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Blow
noncomputable section
variable {n : ℕ}
open Tautological ProjectiveAtlas

def panel (i : Fin (n+1)) (z : H (n+1)) : H (n+1) :=
  beta (basis n) ((coord (basis n) (frame (basis n) i)).symm z)

theorem pivot_eq (i : Fin (n+1)) (z : H (n+1)) : panel i z i = z (Fin.last n) :=
  (formula_144 (basis n) i (Slice.first n 1 z) (Slice.last n 1 z 0)).1

theorem other_eq (i : Fin (n+1)) (z : H (n+1)) (j : Fin n) :
    panel i z (i.succAbove j) = z (Fin.last n) * z j.castSucc :=
  (formula_144 (basis n) i (Slice.first n 1 z) (Slice.last n 1 z 0)).2 j

theorem panel_good (i : Fin (n+1)) (z : H (n+1)) : AnalyticAt ℂ (panel i) z :=
  Atlas.plain_iff.mp ((good_beta (basis n) _).comp
    (regular_write (basis n) (frame (basis n) i) z))

theorem panel_row (i : Fin (n+1)) (z v : H (n+1)) :
    fderiv ℂ (panel i) z v i = v (Fin.last n) := by
  let P (j : Fin (n+1)) : H (n+1) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have e : P i ∘ panel i = (P (Fin.last n)) := funext (pivot_eq i)
  have h := ((P i).hasFDerivAt.comp z (panel_good i z).differentiableAt.hasFDerivAt)
  rw [e] at h
  exact DFunLike.congr_fun (h.unique (P (Fin.last n)).hasFDerivAt) v

theorem panel_other (i : Fin (n+1)) (z v : H (n+1)) (j : Fin n) :
    fderiv ℂ (panel i) z v (i.succAbove j) =
      z (Fin.last n) * v j.castSucc + z j.castSucc * v (Fin.last n) := by
  let P (j : Fin (n+1)) : H (n+1) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have h := ((P (i.succAbove j)).hasFDerivAt.comp z
    (panel_good i z).differentiableAt.hasFDerivAt)
  have k := (P (Fin.last n)).hasFDerivAt.mul (P j.castSucc).hasFDerivAt (x := z)
  have e := h.unique (k.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => other_eq i w j))
  exact DFunLike.congr_fun e v

theorem panel_det (i : Fin (n+1)) (z : H (n+1)) :
    (Jacobian.hol (panel i) z).det = (-1 : ℂ) ^ (i.val + n) * z (Fin.last n) ^ n := by
  let J := Jacobian.hol (panel i) z
  have hm : J.submatrix i.succAbove (Fin.last n).succAbove =
      Matrix.diagonal (fun _ : Fin n => z (Fin.last n)) := by
    ext j k
    simp [J,Jacobian.hol_apply,panel_other,OneOne.e,Pi.single_apply,Matrix.diagonal_apply]
  rw [Matrix.det_succ_row _ i,Finset.sum_eq_single (Fin.last n)]
  · rw [hm,Matrix.det_diagonal]
    simp [Jacobian.hol_apply,panel_row,OneOne.e]
  · intro j _ hj
    simp [Jacobian.hol_apply,panel_row,OneOne.e,Ne.symm hj]
  · simp

end
end KT3.CI.DP.Blow
#print axioms KT3.CI.DP.Blow.panel_det
