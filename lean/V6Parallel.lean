import V6Lemma22

/-! # §2.2. The flat metric in the displayed frames -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open AnalyticGeometry AnalyticGeometry.Picard AnalyticGeometry.Picard.Torus
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext Cech.realModule complexOnO realOnO towerOnO realBase
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8500
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.Deformation
noncomputable section

open KT3.KahlerOne KT3.LaurentFamily
variable {X : TopCat.{0}}
    {A : Atlas X} {n q : ℕ}

/-- The same holomorphic frames in which we differentiate the coefficients
are parallel for the metric making them unit vectors. In particular the
metric and the local differentials agree across overlaps. -/
theorem parallel_from_phases {L : HolBundle.Object A 1} {J : Type} {W : J → Opens X}
    (P : Potential W) (f : ∀ j, Frame L.sheaf (W j))
    (hf : ∀ j k x, x ∈ W j → x ∈ W k →
      Complex.exp (HodgeGauge.factor * (P.p j x : ℂ)) * (ratio (f j) (f k) x)⁻¹ =
        Complex.exp (HodgeGauge.factor * (P.p k x : ℂ))) (j k : J) :
    IsLocallyConstant (fun x : ↥(W j ⊓ W k) => ratio (f j) (f k) x.val) ∧
    ∀ x ∈ W j, x ∈ W k → ‖ratio (f j) (f k) x‖ = 1 := by
  let u : ℝ → ℂ := fun t => Complex.exp (HodgeGauge.factor * (t : ℂ))
  have he (x : X) (hj : x ∈ W j) (hk : x ∈ W k) :
      ratio (f j) (f k) x = (u (P.p k x - P.p j x))⁻¹ := by
    rw [← inv_inj,inv_inv]
    apply mul_left_cancel₀ (Complex.exp_ne_zero (HodgeGauge.factor * (P.p j x : ℂ)))
    rw [hf j k x hj hk]
    dsimp only [u]
    rw [← Complex.exp_add,Complex.ofReal_sub,mul_sub,add_sub_cancel]
  constructor
  · have h : (fun x : ↥(W j ⊓ W k) => ratio (f j) (f k) x.val) =
        (fun t => (u t)⁻¹) ∘ (fun x : ↥(W j ⊓ W k) => P.p k x.val - P.p j x.val) :=
      funext fun x => he x.val x.property.1 x.property.2
    rw [h]
    exact (P.loc j k).comp _
  · intro x hj hk
    rw [he x hj hk,norm_inv,inv_eq_one]
    exact unit_phase _

end
end KT3.CI.Deformation
#print axioms KT3.CI.Deformation.parallel_from_phases
