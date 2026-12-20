import ExteriorDensity

/-! # Reading the connecting equation in a trivialization of O(Y)

The input dκ = f W is imposed before dividing by the defining function f.
Only values of the (0,1) representative and of W at the point are read in
the dual pair of frames. The differential equation for the primitive and
its top coefficient after division are conclusions.
-/
namespace KT3.SerreTube
open ANNS.ScalarExteriorProduct Step2Flat Filter Topology
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.Bidegree
open ANNS.ChapterIII.ComplexGeometry HolBundle
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5800

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {d : ℕ} {b : A.Pure (d+1)}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Object A 1} {x : X}

/-- The denominator is holomorphic, the numerator has saturated holomorphic
degree, and the one-form used to test the connecting class is d-closed. -/
structure LocalLift (D : DisplayRead V E x) (u : V.data.Form ⊤ 0 1)
    (w : (Presentation.Dual.bundle V.data).data.Form ⊤ (d+1) d)
    (s : E → Form E (2*d+1)) (z : E) where
  f : E → ℂ
  κ : E → Form E (2*d)
  β : E → Form E 1
  regular : f z ≠ 0
  df : DifferentiableAt ℝ f z
  dκ : DifferentiableAt ℝ κ z
  dβ : DifferentiableAt ℝ β z
  hol : ∃ h : Alg D.a.val.dim, ofType 1 0 h ∧ dc f z = readAlt D.L 1 h
  top : ∃ h : Alg D.a.val.dim, ofType D.a.val.dim (d-1) h ∧ κ z = readAlt D.L (2*d) h
  test : β z = D.anti u
  closed : extDeriv β z = 0
  lifted : extDeriv κ z = f z • D.dual w
  germ : s =ᶠ[𝓝 z] fun y => wedge ((f y)⁻¹ • κ y) (β y)

theorem LocalLift.density {D : DisplayRead V E x} {u : V.data.Form ⊤ 0 1}
    {w : (Presentation.Dual.bundle V.data).data.Form ⊤ (d+1) d}
    {s : E → Form E (2*d+1)} {z : E} (L : LocalLift D u w s z)
    (g : Fundamental.Metric b) :
    D.jac g (extDeriv s z) = Serre.Excision.density (E := V) g u w x := by
  obtain ⟨a,ha,ea⟩ := L.hol
  obtain ⟨t,ht,et⟩ := L.top
  have hz : left (dc L.f z) (L.κ z) = 0 := by
    rw [ea, et]
    exact readAlt_top D.L ht ha
  rw [L.germ.extDeriv_eq, polar_product L.regular L.df L.dκ L.dβ L.closed hz L.lifted,
    L.test, D.density]

end
end KT3.SerreTube
#print axioms KT3.SerreTube.LocalLift.density
