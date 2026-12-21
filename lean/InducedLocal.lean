import ANNS.ChapterIII.ExteriorMetricPull

/-! # Kähler pullback for a holomorphic immersion in arbitrary dimensions

The Jacobian need not be square. Only positivity uses injectivity of the
differential. Smoothness and naturality of the exterior derivative apply to
every holomorphic map between the coordinate domains.
-/
namespace KT3.InducedLocal
noncomputable section
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open Matrix OneOne NormalCoordinates Filter
open scoped ContDiff Topology Matrix ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable {n m : ℕ} {F : H m → H n} {a : H n → Mat n} {x : H m}

def pulled (a : H n → Mat n) (F : H m → H n) (z : H m) : Mat m :=
  OneOne.pull (a (F z)) (Jacobian.hol F z)

theorem pos {G : Mat n} {U : Matrix (Fin n) (Fin m) ℂ}
    (hG : G.PosDef) (hU : Function.Injective U.mulVec) : (OneOne.pull G U).PosDef :=
  (hG.transpose.conjTranspose_mul_mul_same hU).transpose

theorem immersion_pos (ha : (a (F x)).PosDef) (hinj : Function.Injective (fderiv ℂ F x)) :
    (pulled a F x).PosDef := by
  apply pos ha
  intro u v he
  apply hinj
  rwa [Jacobian.hol_mulVec,Jacobian.hol_mulVec] at he

theorem eval (a : H n → Mat n) (F : H m → H n) (z u v : H m) :
    h (pulled a F z) u v = h (a (F z)) (fderiv ℂ F z u) (fderiv ℂ F z v) := by
  rw [pulled,h_pull,Jacobian.hol_mulVec,Jacobian.hol_mulVec]

theorem entry (a : H n → Mat n) (F : H m → H n) (z : H m) (i j : Fin m) :
    pulled a F z i j = h (a (F z)) (fderiv ℂ F z (e i)) (fderiv ℂ F z (e j)) := by
  rw [← h_e (pulled a F z) i j,eval]

theorem smooth (ha : Smooth a (F x)) (hf : AnalyticAt ℂ F x) : Smooth (pulled a F) x := by
  have hc (i : Fin m) (k : Fin n) :
      ContDiffAt ℝ ∞ (fun y => fderiv ℂ F y (e i) k) x := by
    have hd : ContDiffAt ℂ ∞ (fun y => fderiv ℂ F y (e i)) x :=
      hf.fderiv.contDiffAt.clm_apply contDiffAt_const
    exact (contDiffAt_pi.mp hd k).restrict_scalars ℝ
  intro i j
  simp only [entry,hs]
  refine ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ => ?_
  exact (((ha k l).comp x (hf.contDiffAt.restrict_scalars ℝ)).mul (hc i k)).mul
    (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp x (hc j l))

theorem form_eq (a : H n → Mat n) (hf : DifferentiableAt ℂ F x) :
    form (pulled a F) x = (form a (F x)).compContinuousLinearMap (fderiv ℝ F x) := by
  apply ContinuousAlternatingMap.ext
  intro v
  change _ = form a (F x) (fderiv ℝ F x ∘ v)
  simp only [form_value,eval,(hf.hasFDerivAt.restrictScalars ℝ).fderiv,
    ContinuousLinearMap.coe_restrictScalars',Function.comp_apply]

theorem exterior (ha : Smooth a (F x)) (hf : AnalyticAt ℂ F x) :
    extDeriv (form (pulled a F)) x =
      (extDeriv (form a) (F x)).compContinuousLinearMap (fderiv ℝ F x) := by
  have he : form (pulled a F) =ᶠ[𝓝 x]
      (fun z => (form a (F z)).compContinuousLinearMap (fderiv ℝ F z)) :=
    hf.eventually_analyticAt.mono fun _ hy => form_eq a hy.differentiableAt
  rw [he.extDeriv_eq]
  exact extDeriv_pullback (form_deriv ha) ((hf.contDiffAt (n := 2)).restrict_scalars ℝ) (by simp)

theorem closed (ha : Smooth a (F x)) (hf : AnalyticAt ℂ F x)
    (h : extDeriv (NormalCoordinates.form a) (F x) = 0) :
    extDeriv (NormalCoordinates.form (pulled a F)) x = 0 := by
  rw [exterior ha hf,h]
  rfl

end
end KT3.InducedLocal
#print axioms KT3.InducedLocal.pos
#print axioms KT3.InducedLocal.immersion_pos
#print axioms KT3.InducedLocal.smooth
#print axioms KT3.InducedLocal.exterior
#print axioms KT3.InducedLocal.closed
