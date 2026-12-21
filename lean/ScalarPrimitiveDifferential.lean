import ScalarPrimitiveOne
import HodgeGauge

/-! # Applying the Wirtinger projection to the mixed differential -/

namespace KT3.HodgeGauge
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ManifoldExteriorDerivative ANNS.ChartScalarReconstruction
open StructureDual SerreTube KahlerOne Step2Flat Bidegree
open scoped Topology Classical ContDiff Manifold ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {Y : TopCat.{0}} {A : Atlas Y} {q : ℕ}
    {b : A.Pure (q+1)} (v : HolOne b) (t : Y)
    {f : H (q+1) → ℂ} {y : Y}
    (hy : y ∈ (b.coord t).source)

private theorem db_value {n : ℕ} {g : H n → ℂ} {x : H n}
    (hg : DifferentiableAt ℝ g x) (u : H n) (a : ℂ)
    (h₀ : dc (fun z => factor * g z) x (fun _ => u) = conj a - a)
    (h₁ : dc (fun z => factor * g z) x (fun _ => Complex.I • u) =
      conj (Complex.I * a) - Complex.I * a) :
    Wirtinger.Db g x u = factor⁻¹ * conj a := by
  have d (w : H n) :
      dc (fun z => factor * g z) x (fun _ => w) = factor * fderiv ℝ g x w := by
    change fderiv ℝ (factor • g) x w = _
    rw [(hg.hasFDerivAt.const_smul factor).fderiv]
    rfl
  rw [d] at h₀
  rw [d,map_mul,Complex.conj_I] at h₁
  apply mul_left_cancel₀ factor_ne
  rw [Wirtinger.Db,mul_inv_cancel_left₀ factor_ne]
  linear_combination h₀ / 2 + Complex.I * h₁ / 2 -
    (conj a + a) * Complex.I_mul_I / 2

include hy in
theorem mixed_dbar
    (hf : DifferentiableAt ℝ f (b.coord t y))
    (h : letI := b.charted
         dc (fun z => factor * f z) (b.coord t y) =
           coordinate (b.coord t) (mixed b v) (b.coord t y)) (u : H (q+1)) :
    Wirtinger.Db f (b.coord t y) u = factor⁻¹ * realizeOne u
      (Presentation.Form.point (antiForm b v) (ScalarSection.display b t).val y 0) := by
  let := b.charted
  let w : Fin 1 → H (q+1) := fun _ => u
  let x := b.coord t y
  let a := holCoord b v t x w
  have hv := holCoord_value v t ((b.coord t).map_source hy) w Complex.I
  have hw := holCoord_value v t ((b.coord t).map_source hy) (fun j => Complex.I • w j) 1
  have ha : realizeOne u
      (Presentation.Form.point (antiForm b v) (ScalarSection.display b t).val y 0) = conj a := by
    have ht := Presentation.Form.point_degree (antiForm b v) (ScalarSection.display b t).val hy
      (by trivial) 0
    rw [anti_realize ht u,← ScalarSection.at_point b (antiForm b v) t hy]
    exact sub_left_inj.mp hv.2
  rw [ha]
  apply db_value hf u a
  · rw [h]
    exact hv.2
  · rw [h]
    have he := hw.2
    rw [hv.1] at he
    exact he

end
end KT3.HodgeGauge

#print axioms KT3.HodgeGauge.mixed_dbar
