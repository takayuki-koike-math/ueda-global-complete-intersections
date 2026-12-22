import DPKPEllipticParameter

/-! # §2.1. A section generating the point ideal has full rank -/

open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent HolBundle
open Descent Descent.Frame AnalyticGeometry CurveIndex Cartier Cartier.Twist Principal
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext CurveIndex.carrierCompact
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down.Bertini
noncomputable section

variable {T : Stage} [T2Space T.X] [SecondCountableTopology T.X]
    [CompactSpace T.X] [ConnectedSpace T.X] (b : T.A.Pure 1)

open QuotientCoherence (germAt)

omit [SecondCountableTopology T.X] [CompactSpace T.X] [ConnectedSpace T.X] in
theorem elliptic_rank {W : Opens T.X} {x : T.X} (a : Frame T.L.sheaf W) (hx : x ∈ W)
    (s : sec T.L.sheaf ⊤)
    (he : Ideal.span {germAt T.A.object hx (val a le_rfl (resM le_top s))} =
      T.A.idealStalk {x} x) :
    Function.Surjective (fderiv ℂ
      (components (fun _ : Fin 1 => s) a ∘ (b.coord x).symm) (b.coord x x)) := by
  let F := components (fun _ : Fin 1 => s) a
  let w : T.A.Ring W := val a le_rfl (resM le_top s)
  have hF : F x = 0 := funext fun _ => (elliptic_zero_iff hx w he).mpr rfl
  obtain ⟨u,hu,heq⟩ := elliptic_parameter b hx w he
  let c := b.coord x
  let G := fun y => c y - c x
  have hG : G =ᶠ[𝓝 x] u • F := by
    filter_upwards [heq] with y hy
    funext i
    rw [Subsingleton.elim i 0]
    exact hy.trans (mul_comm _ _)
  have hD : fderiv ℂ (G ∘ c.symm) (c x) = ContinuousLinearMap.id ℂ (H 1) := by
    have e : G ∘ c.symm =ᶠ[𝓝 (c x)] fun z => z - c x := by
      filter_upwards [c.open_target.eventually_mem (c.map_source (b.mem x))] with z hz
      exact congrArg (· - c x) (c.right_inv hz)
    exact e.fderiv_eq.trans (((hasFDerivAt_id (𝕜 := ℂ) (c x)).sub_const (c x)).fderiv)
  have eq := (derivative_scale_zero b hu (components_good (fun _ : Fin 1 => s) a hx) hF hG).symm.trans hD
  intro v
  exact ⟨u x • v, (map_smul _ _ _).trans (DFunLike.congr_fun eq v)⟩

end
end KT3.CI.DP.Down.Bertini
#print axioms KT3.CI.DP.Down.Bertini.elliptic_rank
