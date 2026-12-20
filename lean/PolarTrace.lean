import PolarWedge

/-!
# Two ways of reading the angular density

For the boundary of the tube the test one-form precedes dw/w. For the
exterior its placement follows dw/w and the boundary orientation reverses.
These two signs give the same density. The pulled-back horizontal vectors
and the angular derivative of w are explicit inputs.
-/
namespace KT3.Normal
open ANNS.ScalarExteriorProduct Step2Flat
open MeasureTheory Set
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {X : Type} [TopologicalSpace X] {d : ℕ} {P : Patch X d}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {r t : ℝ} {x : X}

def area (z w : ℂ) := z.re * w.im - z.im * w.re

theorem oriented_circle (t : ℝ) (hr : 0 < r) :
    let a := deriv (fun s => r • dir s) t
    0 < area (dir t) a ∧ 0 < area (-dir t) (-a) := by
  have h : Complex.normSq (dir t) = 1 := by
    rw [Complex.normSq_eq_norm_sq,dir,Complex.norm_exp]
    simp
  rw [Complex.normSq_apply] at h
  dsimp only
  have hd : deriv (fun s => r • dir s) t = r • (Complex.I * dir t) :=
    ((dir_deriv t).const_smul r).deriv
  rw [hd]
  have he : area (dir t) (r • (Complex.I * dir t)) = r := by
    simp only [area,Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_re,Complex.I_im]
    calc
      _ = r * ((dir t).re * (dir t).re + (dir t).im * (dir t).im) := by ring
      _ = r := by rw [h,mul_one]
  refine ⟨hr.trans_eq he.symm, ?_⟩
  simpa only [area,Complex.neg_re,Complex.neg_im,neg_mul_neg] using
    hr.trans_eq he.symm

/-- The unscaled angular derivative of the normal parametrization is a.
The horizontal vectors h are the pushforwards of the base frame.
The smooth factor u incorporates the partition and the base density. -/
structure Trace (P : Patch X d) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (x : X) (t : ℝ) where
  a : E
  h : Fin (2*d) → E
  dw : Form E 1
  u : Form E (2*d)
  angular : oneToLinear dw a = P.D x (r • dir t) (Complex.I * dir t)
  tangent : u h = P.tangential (r,x,t)
  horizontal : ∀ i, oneToLinear dw (h i) = P.horizontal (r,x,t) i
  mixed : ∀ i : Fin (2*d), (-1 : ℂ)^i.val * u (i.succ.removeNth (Matrix.vecCons a h)) =
    P.mixed (r,x,t) i

namespace Trace
variable (F : Trace P E r x t)

def positive :=
  (-(P.w x (r • dir t))⁻¹ • left F.dw F.u) (Matrix.vecCons (r • F.a) F.h)

def exterior :=
  ((P.w x (r • dir t))⁻¹ • left F.dw F.u) (Matrix.vecCons (-(r • F.a)) F.h)

theorem positive_raw : F.positive = P.raw r x t := by
  rw [positive, angular_expansion, map_smul, F.angular, F.tangent, Patch.raw,
    (P.along x r t).deriv, Patch.err]
  simp only [F.horizontal, F.mixed]

theorem exterior_raw : F.exterior = P.raw r x t := by
  let L := (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E)
    (F := ℂ) (n := 2*d)).toContinuousLinearMap (left F.dw F.u)
  rw [← F.positive_raw, exterior, positive, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply]
  change (P.w x (r • dir t))⁻¹ * L (-(r • F.a)) F.h =
    -(P.w x (r • dir t))⁻¹ * L (r • F.a) F.h
  rw [map_neg, ContinuousAlternatingMap.neg_apply, mul_neg, neg_mul]

variable [MeasurableSpace X] (μ : Measure X)

theorem positive_integral (A : ∀ x t, Trace P E r x t) :
    (∫ x, ∫ t in Icc (0:ℝ) (2*Real.pi), (A x t).positive ∂volume ∂μ) =
      P.radialIntegral μ r := by
  simp only [positive_raw, Patch.radialIntegral]

theorem exterior_integral (A : ∀ x t, Trace P E r x t) :
    (∫ x, ∫ t in Icc (0:ℝ) (2*Real.pi), (A x t).exterior ∂volume ∂μ) =
      P.radialIntegral μ r := by
  simp only [exterior_raw, Patch.radialIntegral]

end Trace
end
end KT3.Normal

#print axioms KT3.Normal.Trace.positive_raw
#print axioms KT3.Normal.oriented_circle
#print axioms KT3.Normal.Trace.exterior_raw
#print axioms KT3.Normal.Trace.positive_integral
#print axioms KT3.Normal.Trace.exterior_integral
