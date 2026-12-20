import PolarFactor
import PolarTrace

/-! # The central coefficient of a tube in a normalized Hermitian frame

The first vector of the paired frame absorbs the reciprocal density of
the Hermitian volume. The value in the central fiber is then recovered
from the restrictions of the test form and of the smooth numerator. -/

namespace KT3.SerreTube
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.Bidegree
open ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped ComplexOrder
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 510000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 6700

variable {Y : Type} [TopologicalSpace Y] {A : Atlas Y} {d : ℕ} {b : A.Pure (d+1)}
    {H E : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Object A 1} {x : Y}
    (g : Fundamental.Metric b)

namespace DisplayRead
variable (D : DisplayRead V H x)

def volumeFactor : ℝ :=
  (2:ℝ)^D.a.val.dim * ((D.a.val.baseMetric g).m (D.a.val.e x)).det.re

theorem volumeFactor_pos : 0 < D.volumeFactor g :=
  mul_pos (by positivity)
    (Complex.pos_iff.mp ((D.a.val.baseMetric g).pos _
      (D.a.val.to_domain D.base)).det_pos).1

theorem volumeFactor_cast :
    (D.volumeFactor g : ℂ) =
      (2:ℂ)^D.a.val.dim * ((D.a.val.baseMetric g).m (D.a.val.e x)).det := by
  rw [volumeFactor,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_ofNat]
  exact congrArg ((2:ℂ)^D.a.val.dim * ·)
    (Complex.ext rfl (Complex.pos_iff.mp ((D.a.val.baseMetric g).pos _
      (D.a.val.to_domain D.base)).det_pos).2)

def realFrame (b : A.Pure (d+1)) (i : Fin (2*(d+1))) : H :=
  let h : 2*(d+1) = D.a.val.dim * 2 := by rw [D.dim b]; omega
  D.L.symm (Frame.paired D.a.val.dim (finCongr h i))

def normalized : Fin (2*(d+1)) → H :=
  Matrix.vecCons ((D.volumeFactor g)⁻¹ • D.realFrame b 0)
    (fun i : Fin (2*d+1) => D.realFrame b i.succ)

theorem normalized_apply (α : Form H (2*(d+1))) :
    α (D.normalized g) = D.jac g α := by
  let L := (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := H)
    (F := ℂ) (n := 2*d+1)).toContinuousLinearMap α
  have h : Matrix.vecCons (D.realFrame b 0) (fun i : Fin (2*d+1) => D.realFrame b i.succ)
      = D.realFrame b := by
    funext i
    cases i using Fin.cases <;> rfl
  change L ((D.volumeFactor g)⁻¹ • D.realFrame b 0)
    (fun i : Fin (2*d+1) => D.realFrame b i.succ) = _
  rw [map_smul,ContinuousAlternatingMap.smul_apply,Complex.real_smul,
    Complex.ofReal_inv,D.volumeFactor_cast]
  change _ * α (Matrix.vecCons (D.realFrame b 0) (fun i : Fin (2*d+1) => D.realFrame b i.succ)) =
    α (D.realFrame b) / (2:ℂ)^D.a.val.dim / ((D.a.val.baseMetric g).m (D.a.val.e x)).det
  rw [h,div_div,div_eq_mul_inv,mul_comm]

end DisplayRead

variable {P : Normal.Patch Y (d+1)}
  (u : V.data.Form ⊤ 0 1) (θ : (Presentation.Dual.bundle V.data).data.Form ⊤ (d+1) d)

/-- The restriction formula tests the first argument against a transverse
vector. The remaining arguments are tangent to Y through the map L. -/
structure Center (g : Fundamental.Metric b) (P : Normal.Patch Y (d+1)) (x : Y)
    (H E : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  D : DisplayRead V H x
  T : Normal.Trace P E 0 x 0
  L : H →L[ℝ] E
  e : E
  κ : Form E (2*(d+1))
  β : Form E 1
  transverse : oneToLinear T.dw e ≠ 0
  tangential : T.h = L ∘ D.normalized g
  product : T.u = wedge (normalQuotient T.dw κ e) β
  trace : ∀ w : Fin (2*d+1) → H,
    κ (Matrix.vecCons e (L ∘ w)) = oneToLinear T.dw e * D.dual θ w
  test : β.compContinuousLinearMap L = D.anti u

theorem Center.density [FiniteDimensional ℝ H] (R : Center u θ g P x H E) :
    P.theta x = Serre.Excision.density (E := V) g u θ x := by
  have h : (normalQuotient R.T.dw R.κ R.e).compContinuousLinearMap R.L =
      R.D.dual θ := by
    ext w
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,normalQuotient,
      ContinuousAlternatingMap.smul_apply,smul_eq_mul,insertVector_apply]
    exact (congrArg ((oneToLinear R.T.dw R.e)⁻¹ * ·) (R.trace w)).trans
      (inv_mul_cancel_left₀ R.transverse _)
  have ha := R.T.tangent
  rw [P.restriction,Normal.Excess.vanish,sub_zero] at ha
  rw [← ha,R.product,R.tangential,← R.D.density g u θ,← R.D.normalized_apply]
  exact congrArg (fun t : Form H (2*(d+1)) => t (R.D.normalized g))
    ((wedge_pullback R.L (normalQuotient R.T.dw R.κ R.e) R.β).symm.trans
      (by rw [R.test,h]))

theorem center_density [FiniteDimensional ℝ H]
    (R : ∀ x, Center u θ g P x H E) :
    P.theta = Serre.Excision.density (E := V) g u θ :=
  funext fun x => (R x).density g u θ

end
end KT3.SerreTube

#print axioms KT3.SerreTube.DisplayRead.volumeFactor_pos
#print axioms KT3.SerreTube.DisplayRead.normalized_apply
#print axioms KT3.SerreTube.Center.density
#print axioms KT3.SerreTube.center_density
