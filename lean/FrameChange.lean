import RegularizedGluing

/-! # Comparing parallel frames across changes of chart
The initial equality may be placed on the divisor. The whole connected
open overlap is used, including points where the Laurent expression has
a pole. -/

namespace KT3.SerreTube
open Set Step2Flat
open Filter Topology TopologicalSpace Bundle
open ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
open scoped ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5000

attribute [local instance] testGroup testComplex testReal testFiber tangentFinite


variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {c d : OpenPartialHomeomorph M E} {U V : Set E}
    {α γ : Section (E := E) (M := M) 1}
    (T : TubeFrame U (coordinate c α) (-coordinate c γ))
    (S : TubeFrame V (coordinate d α) (-coordinate d γ))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (hu : IsOpen U) (hv : IsOpen V) {W : Set E}
    (ho : IsOpen W) (hp : IsPreconnected W)
    (hU : W ⊆ U) (hτ : W ⊆ (c.symm.trans d).source)
    (hV : MapsTo (c.symm.trans d) W V)

include hc hd hu hv ho hp hU hτ hV in
theorem frame_change {r s : ℂ} {x y : E} (hx : x ∈ W) (hy : y ∈ W)
    (he : r * T.ε x = s * S.ε (c.symm.trans d x)) :
    r * T.ε y = s * S.ε (c.symm.trans d y) := by
  let f := c.symm.trans d
  have hf := (SmoothChartLocalLp.transition_smooth c d hc hd).mono hτ
  have ha := S.smooth_log.comp hf hV
  have hb := T.smooth_log.mono hU
  have eq : EqOn (fderiv ℝ (S.logFrame ∘ f - T.logFrame)) 0 W := by
    intro z hz
    have h : dc (S.logFrame ∘ f) z = dc T.logFrame z := by
      rw [dc_pull ((hf.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp))
        ((S.smooth_log.contDiffAt (hv.mem_nhds (hV hz))).differentiableAt (by simp)),
        T.dlog hu (hU hz),S.dlog hv (hV hz),
        Pi.neg_apply,Pi.neg_apply,coordinate_transition c d hc hd α (hτ hz),
        coordinate_transition c d hc hd γ (hτ hz)]
      rfl
    have hs := (ha.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    have ht := (hb.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    exact (hs.hasFDerivAt.sub ht.hasFDerivAt).fderiv.trans
      (sub_eq_zero.mpr (by rw [← dc_linear, ← dc_linear T.logFrame,h]))
  have hk := ho.is_const_of_fderiv_eq_zero hp
    ((ha.sub hb).differentiableOn (by simp)) eq hy hx
  have e : S.logFrame (f y) + T.logFrame x = S.logFrame (f x) + T.logFrame y :=
    sub_eq_sub_iff_add_eq_add.mp hk
  have m : S.ε (f y) * T.ε x = S.ε (f x) * T.ε y := by
    simp only [TubeFrame.ε]
    rw [mul_mul_mul_comm,← Complex.exp_add,e,Complex.exp_add,mul_mul_mul_comm]
  apply mul_right_cancel₀ (norm_ne_zero_iff.mp ((T.unit_ε x).trans_ne one_ne_zero))
  change r * T.ε y * T.ε x = s * S.ε (f y) * T.ε x
  rw [mul_assoc,mul_comm (T.ε y),← mul_assoc,he,mul_assoc s _ (T.ε x),m,mul_assoc]

end
end KT3.SerreTube
#print axioms KT3.SerreTube.frame_change
