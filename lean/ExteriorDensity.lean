import ExteriorFrame
import SerreExcision

/-! # The interior coefficient in a local frame and its dual

The input linear isomorphism takes real tangent vectors to their complex
coordinates. The Jacobian is evaluation on the paired frame divided by
the Riemannian volume of that frame. No equality involving a particular
Serre product is assumed.
-/
namespace KT3.SerreTube
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.Bidegree
open ANNS.ChapterIII.ComplexGeometry HolBundle
open HolBundle.Presentation.Partners
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1320000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 6700

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} {d : ℕ} {b : A.Pure (d+1)}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

structure DisplayRead (V : Object A 1) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : X) where
  a : V.data.Inside ⊤
  base : x ∈ a.val.base
  L : E ≃L[ℝ] H a.val.dim

namespace DisplayRead
variable {V : Object A 1} {x : X} (D : DisplayRead V E x) (g : Fundamental.Metric b)
    (u : V.data.Form ⊤ 0 1) (w : (Presentation.Dual.bundle V.data).data.Form ⊤ (d+1) d)

def anti : Form E 1 := readAlt D.L 1 (Presentation.Form.point u D.a.val x 0)

def dual : Form E (2*d+1) :=
  readAlt D.L (2*d+1) (Presentation.Form.point w ((evaluation V.data).display D.a.val) x 0)

omit [T2Space X] [CompactSpace X] [FiniteDimensional ℝ E] in
theorem dim (b : A.Pure (d+1)) : D.a.val.dim = d+1 :=
  Presentation.dim_target D.a.val.admitted (D.a.val.to_domain D.base).1 b

def jac (α : Form E (2*d+1+1)) : ℂ :=
  let e : 2*d+1+1 = D.a.val.dim*2 := by rw [D.dim b]; omega
  α (fun i => D.L.symm (Frame.paired D.a.val.dim (finCongr e i))) /
    (2 : ℂ)^D.a.val.dim / ((D.a.val.baseMetric g).m (D.a.val.e x)).det

omit [T2Space X] [CompactSpace X] in
theorem density : D.jac g (ANNS.ScalarExteriorProduct.wedge (D.dual w) (D.anti u)) =
    Serre.Excision.density (E := V) g u w x := by
  have h₁ := Presentation.Form.point_degree w ((evaluation V.data).display D.a.val)
    (x := x) D.base (show x ∈ (⊤ : TopologicalSpace.Opens X) from trivial) 0
  have h₂ := Presentation.Form.point_degree u D.a.val
    (x := x) D.base (show x ∈ (⊤ : TopologicalSpace.Opens X) from trivial) 0
  have h := (evaluation V.data).localWedge_point w u D.a D.base
  rw [Fin.sum_univ_one] at h
  rw [Serre.Excision.density, Presentation.Hodge.value_eq g _ D.a D.base,
    Presentation.Hodge.localDensity, Presentation.Hodge.quotient]
  change _ = Bidegree.density D.a.val.dim
    (Bidegree.evaluate D.a.val.domain (D.a.val.e x) ((evaluation V.data).localWedge w u D.a)) /
      ((D.a.val.baseMetric g).m (D.a.val.e x)).det
  rw [h, jac, dual, anti, readAlt_wedge D.L h₁ h₂ (by omega)]
  dsimp only
  rw [readAlt_paired]

end DisplayRead
end
end KT3.SerreTube

#print axioms KT3.SerreTube.DisplayRead.density
