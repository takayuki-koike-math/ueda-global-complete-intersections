import ANNS.ChapterIII.ColumnCoordinates

/-! # Recovering smooth families of complex-linear operators from their entries -/

namespace KT3.FrameTransition
noncomputable section
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {r t : ℕ}

private def assemble (r t : ℕ) :
    (Fin r → Fin t → ℂ) →L[ℝ] ((Fin t → ℂ) →L[ℂ] (Fin r → ℂ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => LinearMap.toContinuousLinearMap (Matrix.of M).toLin'
      map_add' := by
        intro M N
        ext v i
        exact congrFun (Matrix.add_mulVec (Matrix.of M) (Matrix.of N) v) i
      map_smul' := by
        intro c M
        ext v i
        exact congrFun (Matrix.smul_mulVec c (Matrix.of M) v) i }

theorem smooth_of_entries {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {M : E → (Fin t → ℂ) →L[ℂ] (Fin r → ℂ)}
    (h : ∀ v i, ContDiffOn ℝ ∞ (fun y => M y v i) U) :
    ContDiffOn ℝ ∞ M U := by
  let A := fun z i j => M z (Pi.basisFun ℂ (Fin t) j) i
  have ha : ContDiffOn ℝ ∞ A U :=
    contDiffOn_pi.mpr fun _ => contDiffOn_pi.mpr fun _ => h _ _
  refine ((assemble r t).contDiff.comp_contDiffOn ha).congr fun z _ => ?_
  apply ContinuousLinearMap.ext
  intro v
  funext i
  change M z v i = ∑ j, M z (Pi.basisFun ℂ (Fin t) j) i * v j
  have he := congrArg (fun x => M z x i) ((Pi.basisFun ℂ (Fin t)).sum_repr v)
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Pi.basisFun_repr] at he
  exact he.symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

end
end KT3.FrameTransition
#print axioms KT3.FrameTransition.smooth_of_entries
