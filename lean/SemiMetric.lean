import SemiFrames

/-! # The global metric and its Chern curvature from a local weight -/
open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical ContDiff ComplexOrder
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation.Hodge
open ComplexGeometry.AnalyticGeometry.Exhaustion
open ANNS.ChapterIII.Ohsawa
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 65536

namespace KT3.CI.Semi
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object}
    {M : Modules.Mod AX.object.space.toRingedSpace} {r n : ℕ}
    {U V : Opens X} {x : X}

variable (s : Fin r → Frame.sec M ⊤) {L : HolBundle.Object AX 1}
    (e : M ≅ L.sheaf) (h : L.data.Metric)

variable {φ w : X → ℝ} (u : Frame M U)

theorem smooth_log {f : X → ℝ} (hf : AX.RealCAt ∞ f x) (hp : 0 < f x) :
    AX.RealCAt ∞ (fun y => Real.log (f y)) x := by
  have hg : ContDiffAt ℝ ∞ (f ∘ (AX.chart x).e.symm) ((AX.chart x).e x) := hf
  exact hg.log (by rw [Function.comp_apply,(AX.chart x).e.left_inv (AX.mem x)]; exact hp.ne')

theorem smooth_shift (hu : x ∈ U)
    (hw : AX.RealCAt ∞ w x) (he : φ =ᶠ[𝓝 x] fun z => Real.log (length e h u z) + w z) :
    AX.RealCAt ∞ φ x := by
  have hs : AX.RealCAt ∞ (length e h u) x := size_smooth L h (localFrame e u) x hu
  have hl := smooth_log hs (size_pos L h (localFrame e u) hu)
  let c := (AX.chart x).e
  have d : ContDiffAt ℝ ∞ ((fun y => Real.log (length e h u y)) ∘ c.symm) (c x) := hl
  have g : ContDiffAt ℝ ∞ (w ∘ c.symm) (c x) := hw
  exact (d.add g).congr_of_eventuallyEq ((c.tendsto_symm (AX.mem x)).eventually he)

theorem shift_length (hφ : AX.RealCOn ∞ φ Set.univ) (z : X) :
    length e (LineWeights.shift h hφ) u z = Real.exp (-φ z) * length e h u z := by
  unfold length Ohsawa.size
  rw [LineWeights.shift_pair,Complex.re_ofReal_mul]

theorem shift_curvature (b : AX.Pure n) (hφ : AX.RealCOn ∞ φ Set.univ) (hu : x ∈ U)
    (he : φ =ᶠ[𝓝 x] fun z => Real.log (length e h u z) + w z) :
    centralCurvature (LineWeights.shift h hφ) b x = levi b w x := by
  rw [curvature_in_frame L _ (localFrame e u) b hu]
  apply levi_near
  filter_upwards [U.isOpen.eventually_mem hu,he] with z hz hz'
  change -Real.log (length e (LineWeights.shift h hφ) u z) = _
  have hp : 0 < length e h u z := size_pos L h (localFrame e u) hz
  rw [shift_length,Real.log_mul (Real.exp_pos _).ne' hp.ne',Real.log_exp,hz']
  ring

/-- Local criterion on the scalar correction of an arbitrary smooth metric. -/
def LocalWeight (b : AX.Pure n) (φ : X → ℝ) (z : X) : Prop :=
  ∃ (U : Opens X) (u : Frame M U) (w : X → ℝ), z ∈ U ∧ AX.RealCAt ∞ w z ∧
    (levi b w z).PosSemidef ∧ φ =ᶠ[𝓝 z] fun y => Real.log (length e h u y) + w y

theorem weight_metric (b : AX.Pure n) (H : ∀ z, LocalWeight e h b φ z) :
    ∃ hφ : AX.RealCOn ∞ φ Set.univ,
      ∀ z, (centralCurvature (LineWeights.shift h hφ) b z).PosSemidef := by
  have hφ : AX.RealCOn ∞ φ Set.univ := by
    intro z _
    obtain ⟨_,v,_,hz,hw,_,he⟩ := H z
    exact smooth_shift e h v hz hw he
  refine ⟨hφ,fun z => ?_⟩
  obtain ⟨_,v,_,hz,_,hp,he⟩ := H z
  rw [shift_curvature e h v b hφ hz he]
  exact hp

end
end KT3.CI.Semi
#print axioms KT3.CI.Semi.smooth_log
#print axioms KT3.CI.Semi.smooth_shift
#print axioms KT3.CI.Semi.shift_length
#print axioms KT3.CI.Semi.shift_curvature
#print axioms KT3.CI.Semi.weight_metric
