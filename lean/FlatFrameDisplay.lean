import FlatParameterCover
import FlatParameterPicard
import FlatArbitraryFrame

/-! # §2.2. Identifying the class of an arbitrary smooth frame -/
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
variable {X : TopCat.{0}} [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    {A : Atlas X} {n q : ℕ}

open ANNS ANNS.ManifoldExteriorDerivative ANNS.ChartScalarReconstruction
open ComplexTangent Step2Flat
open scoped ContDiff
variable {b : A.Pure (q+1)} (g : Fundamental.Metric b) (L : HolBundle.Object A 1)
    (a : Space g)

/-- One family of holomorphic flat frames and unit coefficients realizes
both identities, on all degrees, on the same cover. -/
def Displayed : Prop :=
  ∃ (W : X → Opens X) (P : Potential W), iSup W = ⊤ ∧
    Potential.Differential g a P ∧ HasFrames L P ∧ HodgeGauge.OperatorFormulas g a P

omit [SecondCountableTopology X] in
theorem smooth_of_displayed (h : Displayed g L a) : SmoothFrame g L a := by
  let := b.charted
  obtain ⟨W,P,cov,hd,⟨f,hf⟩,_⟩ := h
  refine ⟨W,f,fun j x => Complex.exp (HodgeGauge.factor * (P.p j x : ℂ)),
    cov,hf,fun _ _ _ => unit_phase _,?_⟩
  intro j t y hy ht
  let z := b.coord t y
  let v : H (q+1) → ℂ := fun w => HodgeGauge.factor * (P.p j ((b.coord t).symm w) : ℂ)
  have hs : ContDiffAt ℝ ∞ v z :=
    contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hd j t y hy ht).1)
  refine ⟨hs.cexp,?_⟩
  have he : dc (fun w => Complex.exp (v w)) z = Complex.exp (v z) • dc v z := by
    apply ContinuousAlternatingMap.ext
    intro u
    change fderiv ℝ (fun w => Complex.exp (v w)) z (u 0) = Complex.exp (v z) • fderiv ℝ v z (u 0)
    rw [(hs.differentiableAt (by simp)).hasFDerivAt.cexp.fderiv]
    rfl
  refine he.trans ?_
  have hv : v z = HodgeGauge.factor * (P.p j y : ℂ) := by
    simp only [v,z,(b.coord t).left_inv ht]
  rw [hv]
  exact congrArg (_ • ·) (hd j t y hy ht).2

variable [MeasurableSpace X] [BorelSpace X] (hk : g.Kahler)

theorem class_of_smooth (h : SmoothFrame g L a) :
    (parameter g hk a).val = Line.cl L := by
  obtain ⟨W,P,cov,hd,hf⟩ := smooth_frame_potential g L a h
  rw [parameter_class,CLPT.potential_class g hk cov a P hd]
  exact (has_frames_iff L cov P).mp hf

theorem display_of_class (h : (parameter g hk a).val = Line.cl L) : Displayed g L a := by
  obtain ⟨W,cov,adm⟩ := balls b
  obtain ⟨P,hd⟩ := Potential.exists_admissible g a hk adm
  refine ⟨W,P,cov,hd,(has_frames_iff L cov P).mpr ?_,HodgeGauge.operator_formulas g hk a P hd⟩
  rwa [parameter_class,CLPT.potential_class g hk cov a P hd] at h

end
end KT3.CI.Deformation
#print axioms KT3.CI.Deformation.smooth_of_displayed
#print axioms KT3.CI.Deformation.class_of_smooth
#print axioms KT3.CI.Deformation.display_of_class
