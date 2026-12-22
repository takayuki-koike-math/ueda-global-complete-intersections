import FlatPotentialClass
import FlatUnitLog
import CLPTWindow
import LocalCoefficient

/-! # Lemma 2.2. Recovering real potentials from a smooth unit frame

The input coefficients need not have prescribed logarithms. Refine the
cover, take real logarithms in turns, and differentiate the exponential
identity on each smaller open set.
-/

open CategoryTheory TopologicalSpace Filter
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.ManifoldExteriorDerivative ANNS.ChartScalarReconstruction
open HolBundle ComplexTangent
open scoped Topology ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8100
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.Deformation
noncomputable section
open KahlerOne LaurentFamily Step2Flat
open KT3.ResidueStalks.VolumeFrame (shrink)

variable {X : TopCat.{0}} [T2Space X] [CompactSpace X] {A : Atlas X}
    {q : ℕ} {b : A.Pure (q+1)}
    (g : Fundamental.Metric b) (L : HolBundle.Object A 1) (a : Space g)

/-- Coefficients of one smooth unit frame in holomorphic parallel frames.
The last equation gives its connection form in every coordinate chart. -/
def SmoothFrame : Prop :=
  letI := b.charted
  ∃ (W : X → Opens X) (f : ∀ j, Frame L.sheaf (W j)) (u : X → X → ℂ),
    iSup W = ⊤ ∧
    (∀ j k x, x ∈ W j → x ∈ W k → u j x * (ratio (f j) (f k) x)⁻¹ = u k x) ∧
    (∀ j x, x ∈ W j → ‖u j x‖ = 1) ∧
    ∀ j t x, x ∈ W j → x ∈ (b.coord t).source →
      ContDiffAt ℝ ∞ (fun z => u j ((b.coord t).symm z)) (b.coord t x) ∧
      dc (fun z => u j ((b.coord t).symm z)) (b.coord t x) =
        u j x • coordinate (b.coord t) (mixedSpace g a) (b.coord t x)

private theorem log_differential {n : ℕ} {f u : H n → ℂ} {z : H n} {α : Step2Flat.Form (H n) 1}
    (hf : DifferentiableAt ℝ f z) (he : (fun w => Complex.exp (f w)) =ᶠ[𝓝 z] u)
    (hu : dc u z = u z • α) : dc f z = α := by
  have hd : dc (fun w => Complex.exp (f w)) z = Complex.exp (f z) • dc f z := by
    apply ContinuousAlternatingMap.ext
    intro v
    change fderiv ℝ (fun w => Complex.exp (f w)) z (v 0) =
      Complex.exp (f z) • fderiv ℝ f z (v 0)
    rw [hf.hasFDerivAt.cexp.fderiv]
    rfl
  have he' : dc (fun w => Complex.exp (f w)) z = dc u z := by
    unfold dc
    rw [he.fderiv_eq]
  have hc := hd.symm.trans (he'.trans hu)
  rw [← he.self_of_nhds] at hc
  apply ContinuousAlternatingMap.ext
  intro v
  exact mul_left_cancel₀ (Complex.exp_ne_zero _)
    (congrArg (fun T : Step2Flat.Form (H n) 1 => T v) hc)

/-- The initial frame may be given on any cover indexed by the points.
The logarithms on the refinement have locally constant differences. -/
theorem smooth_frame_potential (h : SmoothFrame g L a) :
    ∃ (V : X → Opens X) (P : Potential V), iSup V = ⊤ ∧
      Potential.Differential g a P ∧ HasFrames L P := by
  let := b.charted
  obtain ⟨W,f,u,cov,compat,unit,hd⟩ := h
  have full (x : X) : ∃ j, x ∈ W j :=
    Opens.mem_iSup.mp (show x ∈ iSup W by rw [cov]; trivial)
  choose j hj using full
  choose V hv hs p hp hsm using fun x =>
    unit_log b (W (j x)) (u (j x)) (unit (j x))
      (fun t y hy ht => (hd (j x) t y hy ht).1) x (hj x)
  have hloc (x : X) : Potential.Local g a (V x) (p x) := by
    intro t y hy ht
    refine ⟨hsm x t y hy ht,?_⟩
    let c := b.coord t
    let l := fun z => HodgeGauge.factor * (p x (c.symm z) : ℂ)
    have hl : DifferentiableAt ℝ l (c y) :=
      (Potential.scaled_smooth (hsm x t y hy ht)).differentiableAt (by simp)
    have he : (fun z => Complex.exp (l z)) =ᶠ[𝓝 (c y)] (fun z => u (j x) (c.symm z)) := by
      filter_upwards [(c.tendsto_symm ht).eventually ((V x).isOpen.eventually_mem hy)] with z hz
      exact hp x _ hz
    apply log_differential hl he
    rw [c.left_inv ht]
    exact (hd (j x) t y (hs x hy) ht).2
  let P : Potential V := ⟨p,fun r s => (hloc r).difference (hloc s)⟩
  refine ⟨V,P,top_unique (fun x _ => Opens.mem_iSup.mpr ⟨x,hv x⟩),hloc,
    fun x => shrink (f (j x)) (hs x),?_⟩
  intro r s x hr ht
  change Complex.exp (HodgeGauge.factor * (p r x : ℂ)) * _ =
    Complex.exp (HodgeGauge.factor * (p s x : ℂ))
  rw [hp r x hr,hp s x ht,CLPT.ratio_restrict _ _ _ _ hr ht]
  exact compat (j r) (j s) x (hs r hr) (hs s ht)

end
end KT3.CI.Deformation

#print axioms KT3.CI.Deformation.SmoothFrame
#print axioms KT3.CI.Deformation.smooth_frame_potential
