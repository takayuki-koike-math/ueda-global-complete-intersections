import BorelFrames
import DiskRotation

/-! # One measurable angular reference, smooth frames over each patch -/
namespace ANNS.NormalTube.AngularFrame
open Bundle NormalGeometry Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold
open ANNS.BoxFormStokes ANNS.EmbeddedBoundary ANNS.ChapterIII.ComplexTangent
open KT3.SerreTube.Face
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 65536

variable {F E : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y M : Type} [TopologicalSpace Y] [ChartedSpace F Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : NativeMetric E M} {i : Y → M}


variable {ι : Type} {U : ι → Set Y} (C : FiberRotation.FrameChoice U) (A : ι → AngularFrame g F i)

theorem base_symm (V : AngularFrame g F i) (w : normalSet g F i) :
    (V.e.symm w).1 = w.val.1 := (V.base _).symm.trans
      (congrArg (fun v : normalSet g F i => v.val.1) (V.e.apply_symm_apply w))

def joint : AngularFrame g F i where
  e :=
    { toFun := fun p => (A (C.index p.1)).e p
      invFun := fun w => (A (C.index w.val.1)).e.symm w
      left_inv := by
        intro p
        dsimp only
        rw [base, Equiv.symm_apply_apply]
      right_inv := by
        intro w
        dsimp only
        rw [base_symm, Equiv.apply_symm_apply] }
  base p := (A _).base p
  length p := (A _).length p

variable {u : ι → ι → Y → ℂ}
    (hu : ∀ a b, ∀ y ∈ U a ∩ U b, ‖u a b y‖ = 1)
    (transition : ∀ a b, ∀ y ∈ U a ∩ U b, ∀ z : ℂ,
      (A b).e (y,z) = (A a).e (y,z * u a b y))

include transition in
theorem joint_local {a : ι} {y : Y} (hy : y ∈ U a) (z : ℂ) :
    ((joint C A).spin (C.factor u a) (C.factor_unit hu a)).e (y,z) = (A a).e (y,z) := by
  change (A (C.index y)).e (y,z / C.factor u a y) = _
  have hn := norm_ne_zero_iff.mp ((C.factor_unit hu a y).trans_ne one_ne_zero)
  rw [transition a (C.index y) y ⟨hy,C.mem y⟩,← C.factor_eq u hy,div_mul_cancel₀ _ hn]

include transition in
theorem joint_agrees {a : ι} {p : Y × ℂ} (h : p.1 ∈ U a) :
    ⇑((joint C A).spin (C.factor u a) (C.factor_unit hu a)).e =ᶠ[𝓝 p] ⇑(A a).e := by
  filter_upwards [((C.opened a).preimage continuous_fst).mem_nhds (show p ∈ Prod.fst ⁻¹' U a from h)]
    with q hq
  exact joint_local C A hu transition (show q.1 ∈ U a from hq) q.2

include transition in
theorem joint_cont {a : ι} {p : Y × ℂ} (h : p.1 ∈ U a) (hc : ContinuousAt (A a).e p) :
    ContinuousAt ((joint C A).spin (C.factor u a) (C.factor_unit hu a)).e p :=
  hc.congr (joint_agrees C A hu transition h).symm

end
end ANNS.NormalTube.AngularFrame
#print axioms ANNS.NormalTube.AngularFrame.joint_local
#print axioms ANNS.NormalTube.AngularFrame.joint_agrees
#print axioms ANNS.NormalTube.AngularFrame.joint_cont
