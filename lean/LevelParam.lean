module

public import LevelOrientation

/-! # Positive parametrizations in a defining-function chart

A parametrization known to be positive in any reference box has the
correct signed Jacobian on a level patch. The reference box need not
be the one originally used to define that patch. -/
@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6500

namespace ANNS.EmbeddedBoundary.LevelChart
open ANNS.BoxFormStokes
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ} {x : M}
    {R : PositiveAtlas E M n} {u : M → ℝ}
    (P : LevelChart R u x)

theorem jac_positive (q : M) {y : M} (hy : y ∈ P.a.e.source)
    (hq : y ∈ (R.ref q).e.source) : 0 < P.sign * (R.ref q).jac P.a y := by
  have hh := (P.a.jac_comp (R.ref q) (R.ref x) hy hq (P.sub hy)).symm
  have hi := (P.a.jac_comp (R.ref q) P.a hy hq hy).symm.trans (P.a.jac_self hy)
  have h : 0 < P.sign * P.a.jac (R.ref q) y := by
    apply pos_of_mul_pos_left _ (R.pos q x y hq (P.sub hy)).le
    rw [mul_assoc,mul_comm (P.a.jac (R.ref q) y),hh]
    exact P.positive y hy
  convert mul_pos h (sq_pos_of_ne_zero ((R.ref q).jac_ne P.a hq hy)) using 1
  calc
    _ = P.sign * (R.ref q).jac P.a y * 1 := (mul_one _).symm
    _ = _ := by rw [← hi]; ring

/-- Transfer a parametrization from one positive reference chart into
the coordinates used by the half-space patch. -/
theorem positive_param {Ψ : Model n → M} {z : Model n}
    (hz : Ψ z ∈ P.a.e.source) (hΨ : ContinuousAt Ψ z)
    (q : M) (hq : Ψ z ∈ (R.ref q).e.source)
    (hs : ContDiffAt ℝ 1 ((R.ref q).e ∘ Ψ) z)
    (hp : 0 < (fderiv ℝ ((R.ref q).e ∘ Ψ) z).det) :
    ContDiffAt ℝ 1 (P.a.e ∘ Ψ) z ∧
      0 < P.sign * (fderiv ℝ (P.a.e ∘ Ψ) z).det := by
  let B := R.ref q
  have he : P.a.e ∘ Ψ =ᶠ[𝓝 z] (B.coord P.a) ∘ (B.e ∘ Ψ) := by
    filter_upwards [hΨ.preimage_mem_nhds (B.e.open_source.mem_nhds hq)] with w hw
    exact congrArg P.a.e (B.e.left_inv hw).symm
  have ha : ContDiffAt ℝ 1 (B.coord P.a) ((B.e ∘ Ψ) z) :=
    ((B.smooth P.a).contDiffAt ((B.e.symm.trans P.a.e).open_source.mem_nhds
      (B.src P.a hq hz))).of_le (by simp)
  refine ⟨(ha.comp z hs).congr_of_eventuallyEq he,?_⟩
  rw [he.fderiv_eq,fderiv_comp _ (ha.differentiableAt one_ne_zero)
    (hs.differentiableAt one_ne_zero)]
  have hdet := LinearMap.det_comp
    (fderiv ℝ (B.coord P.a) ((B.e ∘ Ψ) z)).toLinearMap
    (fderiv ℝ (B.e ∘ Ψ) z).toLinearMap
  change 0 < P.sign * LinearMap.det
    ((fderiv ℝ (B.coord P.a) ((B.e ∘ Ψ) z)).toLinearMap.comp
      (fderiv ℝ (B.e ∘ Ψ) z).toLinearMap)
  rw [hdet,← mul_assoc]
  exact mul_pos (P.jac_positive q hz hq) hp

end ANNS.EmbeddedBoundary.LevelChart

#print axioms ANNS.EmbeddedBoundary.LevelChart.jac_positive
#print axioms ANNS.EmbeddedBoundary.LevelChart.positive_param
