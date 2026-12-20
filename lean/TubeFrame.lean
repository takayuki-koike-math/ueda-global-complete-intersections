import HolomorphicCoefficient
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# The connection and the parallel frame on a tubular chart

In the unit frame on the tube write α for π*(bar b − b), β for
−(bar ã − ã). A local potential u for b lives on the base, and a
potential v for ã on the ambient chart. The frame coefficient is
c exp(−(bar u − u) ∘ π − (bar v − v)).
-/
namespace KT3
open Filter Topology Set Step2Flat
open ContinuousAlternatingMap (constOfIsEmptyLIE alternatizeUncurryFin_apply)
open scoped ContDiff ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {x : E}

def skew (u : E → ℂ) (x : E) := conj (u x) - u x

theorem skew_smooth {u : E → ℂ} (hu : ContDiffOn ℝ ∞ u U) :
    ContDiffOn ℝ ∞ (skew u) U :=
  (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hu).sub hu

theorem dc_skew {u : E → ℂ} (hu : DifferentiableAt ℝ u x) (w : Fin 1 → E) :
    dc (skew u) x w = conj (fderiv ℝ u x (w 0)) - fderiv ℝ u x (w 0) := by
  have h := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
    hu.hasFDerivAt).sub hu.hasFDerivAt
  change fderiv ℝ (Complex.conjCLE.toContinuousLinearMap ∘ u - u) x (w 0) = _
  rw [h.fderiv]
  rfl

theorem dc_pull {π : E → F} {u : F → ℂ} (hp : DifferentiableAt ℝ π x)
    (hu : DifferentiableAt ℝ u (π x)) :
    dc (u ∘ π) x = (dc u (π x)).compContinuousLinearMap (fderiv ℝ π x) := by
  ext v
  change fderiv ℝ (u ∘ π) x (v 0) = _
  rw [fderiv_comp x hu hp]
  rfl

private theorem dc_degree_zero {u : E → ℂ} (hu : DifferentiableAt ℝ u x) :
    dc u x = extDeriv (fun y => constOfIsEmptyLIE ℝ E ℂ (Fin 0) (u y)) x := by
  let L := (constOfIsEmptyLIE ℝ E ℂ (Fin 0)).toContinuousLinearMap
  have hd : fderiv ℝ (fun y => constOfIsEmptyLIE ℝ E ℂ (Fin 0) (u y)) x =
      L.comp (fderiv ℝ u x) := (L.hasFDerivAt.comp x hu.hasFDerivAt).fderiv
  ext v
  rw [extDeriv, hd, alternatizeUncurryFin_apply, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  rfl

theorem dc_closed {u : E → ℂ} (ho : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) (hx : x ∈ U) :
    extDeriv (dc u) x = 0 := by
  let L := (constOfIsEmptyLIE ℝ E ℂ (Fin 0)).toContinuousLinearMap
  have he : dc u =ᶠ[𝓝 x] extDeriv (L ∘ u) :=
    (ho.eventually_mem hx).mono fun y hy =>
      dc_degree_zero ((hu.contDiffAt (ho.mem_nhds hy)).differentiableAt (by simp))
  rw [he.extDeriv_eq]
  exact extDeriv_extDeriv_apply ((L.contDiff.comp_contDiffOn hu).contDiffAt
    (ho.mem_nhds hx)) (by simp)

/-- A primitive of a smooth closed one-form in a convex coordinate
neighborhood, obtained by integrating on the segment from z. -/
theorem segment_primitive {η : E → E →L[ℝ] ℂ} (ho : IsOpen U) (hc : Convex ℝ U)
    (hw : ContDiffOn ℝ ∞ η U) (hs : ∀ y ∈ U, ∀ u v,
      fderiv ℝ η y u v = fderiv ℝ η y v u) {z : E} (hz : z ∈ U) :
    let f := fun x => ∫ᶜ w in Path.segment z x, η w
    ContDiffOn ℝ ∞ f U ∧ f z = 0 ∧ ∀ x ∈ U, HasFDerivAt f (η x) x := by
  intro f
  have hd (x : E) (hx : x ∈ U) : HasFDerivAt f (η x) x := by
    apply HasFDerivWithinAt.hasFDerivAt _ (ho.mem_nhds hx)
    exact hc.hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivWithinAt_symmetric
      (fun y hy => ((hw.contDiffAt (ho.mem_nhds hy)).differentiableAt
        (by simp)).hasFDerivAt.hasFDerivWithinAt) (fun y hy v _ w _ => hs y hy v w) hz hx
  refine ⟨(contDiffOn_infty_iff_fderiv_of_isOpen ho).mpr ⟨fun y hy =>
    (hd y hy).differentiableAt.differentiableWithinAt, hw.congr fun y hy =>
      (hd y hy).fderiv⟩, ?_, hd⟩
  simp [f, curveIntegral_segment]

/-- A local frame specified by the tube projection and the two local
primitives. The constant records the choice of the parallel frame at one
base point. The extension in the normal direction is determined below. -/
structure TubeFrame (U : Set E) (α β : E → Form E 1) where
  F : Type
  [group : NormedAddCommGroup F]
  [vector : NormedSpace ℝ F]
  W : Set F
  openW : IsOpen W
  π : E → F
  maps : MapsTo π U W
  smoothπ : ContDiffOn ℝ ∞ π U
  u : F → ℂ
  v : E → ℂ
  smoothu : ContDiffOn ℝ ∞ u W
  smoothv : ContDiffOn ℝ ∞ v U
  pull : ∀ y ∈ U, α y = (dc (skew u) (π y)).compContinuousLinearMap (fderiv ℝ π y)
  twist : ∀ y ∈ U, β y = -dc (skew v) y
  c : ℂ
  unit : ‖c‖ = 1

attribute [instance] TubeFrame.group TubeFrame.vector

namespace TubeFrame
variable {α β : E → Form E 1} (T : TubeFrame U α β)

def logFrame (y : E) := -(skew T.u (T.π y) + skew T.v y)
def ε (y : E) := T.c * Complex.exp (T.logFrame y)

theorem unit_ε (y : E) : ‖T.ε y‖ = 1 := by
  simp [ε, T.unit, Complex.norm_exp, logFrame, skew]

theorem smooth_log : ContDiffOn ℝ ∞ T.logFrame U :=
  (((skew_smooth T.smoothu).comp T.smoothπ T.maps).add (skew_smooth T.smoothv)).neg

theorem smooth_ε : ContDiffOn ℝ ∞ T.ε U := contDiffOn_const.mul T.smooth_log.cexp

theorem α_eq (ho : IsOpen U) (hx : x ∈ U) : α x = dc (skew T.u ∘ T.π) x := by
  rw [T.pull x hx]
  exact (dc_pull ((T.smoothπ.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp))
    (((skew_smooth T.smoothu).contDiffAt
      (T.openW.mem_nhds (T.maps hx))).differentiableAt (by simp))).symm

include T in
theorem flat (ho : IsOpen U) (hx : x ∈ U) : extDeriv α x = 0 := by
  have he : α =ᶠ[𝓝 x] dc (skew T.u ∘ T.π) :=
    (ho.eventually_mem hx).mono fun _ hy => T.α_eq ho hy
  rw [he.extDeriv_eq]
  exact dc_closed ho ((skew_smooth T.smoothu).comp T.smoothπ T.maps) hx

include T in
theorem smooth_α [FiniteDimensional ℝ E] (ho : IsOpen U) : ContDiffOn ℝ ∞ α U :=
  (smooth_dc ho ((skew_smooth T.smoothu).comp T.smoothπ T.maps)).congr
    fun _ hy => T.α_eq ho hy

theorem dlog (ho : IsOpen U) (hx : x ∈ U) : dc T.logFrame x = β x - α x := by
  let f := skew T.u ∘ T.π
  let g := skew T.v
  have hf := (((skew_smooth T.smoothu).comp T.smoothπ T.maps).contDiffAt
    (ho.mem_nhds hx)).differentiableAt (by simp)
  have hg := ((skew_smooth T.smoothv).contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have hd : fderiv ℝ T.logFrame x = -(fderiv ℝ f x + fderiv ℝ g x) :=
    (hf.hasFDerivAt.add hg.hasFDerivAt).neg.fderiv
  rw [T.α_eq ho hx, T.twist x hx]
  ext w
  change fderiv ℝ T.logFrame x (w 0) = -fderiv ℝ g x (w 0) - fderiv ℝ f x (w 0)
  rw [hd, neg_apply, add_apply, neg_add_rev, sub_eq_add_neg]

theorem frame (ho : IsOpen U) (hx : x ∈ U) :
    dc T.ε x + T.ε x • α x = T.ε x • β x := by
  have h := ((T.smooth_log.contDiffAt (ho.mem_nhds hx)).differentiableAt
    (by simp)).hasFDerivAt.cexp.const_mul T.c
  have hd : dc T.ε x = T.ε x • dc T.logFrame x := by
    ext v
    change fderiv ℝ T.ε x (v 0) = T.ε x * fderiv ℝ T.logFrame x (v 0)
    have he : fderiv ℝ T.ε x = T.c • Complex.exp (T.logFrame x) • fderiv ℝ T.logFrame x :=
      h.fderiv
    rw [he, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ε, mul_assoc]
  rw [hd, T.dlog ho hx]
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sub_apply, smul_eq_mul, mul_sub, sub_add_cancel]

/-- Parallel identification along each normal disc, in terms of the
primitive of the twisting connection. -/
theorem normal_transport {y : E} (he : T.π y = T.π x) :
    T.ε y = T.ε x * Complex.exp (skew T.v x - skew T.v y) := by
  rw [ε, ε, mul_assoc, ← Complex.exp_add, logFrame, logFrame, he]
  congr 2
  abel

/-- A transition between two parallel frames on a connected common
chart is determined by its value at a single point. -/
theorem transition (S : TubeFrame U α β) (ho : IsOpen U) (hc : IsPreconnected U)
    {τ : ℂ} (hx : x ∈ U) (hτ : S.ε x = τ * T.ε x) (y : E) (hy : y ∈ U) :
    S.ε y = τ * T.ε y := by
  have hd : EqOn (fderiv ℝ (S.logFrame - T.logFrame)) 0 U := by
    intro z hz
    have hf : fderiv ℝ S.logFrame z = fderiv ℝ T.logFrame z := by
      rw [← dc_linear, ← dc_linear T.logFrame, S.dlog ho hz, T.dlog ho hz]
    have hs := (S.smooth_log.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    have ht := (T.smooth_log.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    exact (hs.hasFDerivAt.sub ht.hasFDerivAt).fderiv.trans (sub_eq_zero.mpr hf)
  have he := ho.is_const_of_fderiv_eq_zero hc
    ((S.smooth_log.sub T.smooth_log).differentiableOn (by simp)) hd hy hx
  have hp : S.logFrame y + T.logFrame x = S.logFrame x + T.logFrame y := by
    have h : S.logFrame y - T.logFrame y = S.logFrame x - T.logFrame x := he
    exact sub_eq_sub_iff_add_eq_add.mp h
  have hne : T.ε x ≠ 0 := norm_ne_zero_iff.mp ((T.unit_ε x).trans_ne one_ne_zero)
  apply mul_right_cancel₀ hne
  calc
    _ = S.ε x * T.ε y := by
      simp only [ε]
      rw [mul_mul_mul_comm, ← Complex.exp_add, hp, Complex.exp_add, mul_mul_mul_comm]
    _ = _ := by rw [hτ, mul_assoc, mul_assoc, mul_comm (T.ε x)]

end TubeFrame
end
end KT3

#print axioms KT3.dc_skew
#print axioms KT3.dc_pull
#print axioms KT3.dc_closed
#print axioms KT3.segment_primitive
#print axioms KT3.TubeFrame.unit_ε
#print axioms KT3.TubeFrame.flat
#print axioms KT3.TubeFrame.frame
#print axioms KT3.TubeFrame.normal_transport
#print axioms KT3.TubeFrame.transition
