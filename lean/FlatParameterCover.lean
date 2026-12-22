import FlatPotentialClass
import FlatGaugeOperators
import FlatParameterPoint

/-! # §2.2. The cover and the unitary transition functions -/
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

open CoordinateChoice

theorem balls (b : A.Pure (q+1)) :
    ∃ W : X → Opens X, iSup W = ⊤ ∧ ∀ j, Potential.Admissible b (W j) := by
  have H (x : X) : ∃ U : Opens X, x ∈ U ∧ Potential.Admissible b U := by
    let e := b.coord x
    obtain ⟨r,hr,h⟩ := radius e (b.mem x) (show Set.univ ∈ 𝓝 x from univ_mem)
    let B := Metric.ball (e x) r
    have ht : B ⊆ e.target := fun _ hz => (h (Metric.ball_subset_closedBall hz)).1
    let U := patch e B Metric.isOpen_ball ht
    have hm : x ∈ U := (patch_mem e Metric.isOpen_ball ht).mpr ⟨b.mem x,Metric.mem_ball_self hr⟩
    have hs : (U : Set X) ⊆ e.source := fun _ hz => ((patch_mem e Metric.isOpen_ball ht).mp hz).1
    refine ⟨U,hm,Potential.Chart.admissible ⟨x,hs,?_,x,hm⟩⟩
    change Convex ℝ (e '' (patch e B Metric.isOpen_ball ht : Set X))
    rw [patch_image]
    exact convex_ball (e x) r
  choose W hw ha using H
  refine ⟨W,top_unique ?_,ha⟩
  intro x _
  exact (le_iSup W x : W x ≤ iSup W) (hw x)

theorem unit_phase (r : ℝ) :
    ‖Complex.exp (HodgeGauge.factor * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp [HodgeGauge.factor,Complex.mul_re]

theorem parallel_ratios {L : HolBundle.Object A 1} {J : Type} {W : J → Opens X}
    (P : Potential W) (h : HasFrames L P) :
    ∃ f : ∀ j, Frame L.sheaf (W j), ∀ j k x, x ∈ W j → x ∈ W k →
      Complex.exp (HodgeGauge.factor * (P.p j x : ℂ)) * (ratio (f j) (f k) x)⁻¹ =
        Complex.exp (HodgeGauge.factor * (P.p k x : ℂ)) ∧ ‖ratio (f j) (f k) x‖ = 1 := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f,fun j k x hj hk => ⟨hf j k x hj hk,?_⟩⟩
  have hu := congrArg norm (hf j k x hj hk)
  rw [norm_mul,norm_inv,unit_phase,unit_phase,one_mul,inv_eq_one] at hu
  exact hu

end
end KT3.CI.Deformation
#print axioms KT3.CI.Deformation.balls
#print axioms KT3.CI.Deformation.unit_phase
#print axioms KT3.CI.Deformation.parallel_ratios
