import DPGenericMatrix

/-! # §2.2. Open projections onto successive lists of rows -/
open Filter Set
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open scoped Topology Classical
set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

namespace KT3.CI.DP.Down
noncomputable section
variable {r : ℕ}

def rows (n : ℕ) (j : Fin (r+1)) :
    (Fin (r+1) → H n) →L[ℂ] (Fin (r-j.val+1) → H n) :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (suffixIndex j k)

theorem rows_apply (n : ℕ) (j : Fin (r+1)) (A : Fin (r+1) → H n)
    (k : Fin (r-j.val+1)) : rows n j A k = A (suffixIndex j k) := rfl

theorem surj_rows (n : ℕ) (j : Fin (r+1)) : Function.Surjective (rows n j) := by
  have hJ : Function.Injective (suffixIndex j) := by
    intro a b ha
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val ha))
  intro v
  refine ⟨Function.extend (suffixIndex j) v 0,?_⟩
  funext k
  exact hJ.extend_apply v 0 k

theorem open_rows (n : ℕ) (j : Fin (r+1)) : IsOpenMap (rows n j) :=
  (rows n j).isOpenMap (surj_rows n j)

end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.rows_apply
#print axioms KT3.CI.DP.Down.surj_rows
#print axioms KT3.CI.DP.Down.open_rows
