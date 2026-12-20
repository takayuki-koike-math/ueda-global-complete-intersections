import ExteriorDensity
import KahlerPull

/-! # Vanishing of the holomorphic component of the inner one-form

The Serre dual coefficient already has maximal holomorphic degree. Hence
the real alternating product with the (1,0) component vanishes as a form
before any choice of tangent frame or volume normalization.
-/
namespace KT3.SerreTube
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry HolBundle
open HolBundle.Presentation.Partners
open StructureDual KahlerOne CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 6700

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem readAlt_wedge_hol {n d k : ℕ} (L : E ≃L[ℝ] H n) (hd : n = d+1)
    {a b : Bidegree.Alg n} (ha : Bidegree.ofType (d+1) d a) (hb : Bidegree.ofType 1 0 b) :
    wedge (readAlt L k a) (readAlt L 1 b) = 0 := by
  subst n
  have h := readAlt_top (k := k) L ha hb
  rw [left_eq] at h
  exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

namespace DisplayRead

section General
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {d : ℕ}
    {V : Object A 1} {x : X} (D : DisplayRead V E x)
    (w : (Presentation.Dual.bundle V.data).data.Form ⊤ (d+1) d)
    (u : V.data.Form ⊤ 1 0)

def holRead : Form E 1 := readAlt D.L 1 (Presentation.Form.point u D.a.val x 0)

theorem dual_holRead_zero (b : A.Pure (d+1)) :
    wedge (D.dual w) (D.holRead u) = 0 := by
  have h₁ := Presentation.Form.point_degree w ((evaluation V.data).display D.a.val)
    (x := x) D.base (show x ∈ (⊤ : TopologicalSpace.Opens X) from trivial) 0
  have h₂ := Presentation.Form.point_degree u D.a.val
    (x := x) D.base (show x ∈ (⊤ : TopologicalSpace.Opens X) from trivial) 0
  exact readAlt_wedge_hol D.L (D.dim b) h₁ h₂

end General

variable {Y : TopCat.{0}} {A : Atlas Y} {q : ℕ} {by' : A.Pure (q+1)} {y : Y}
    (D : DisplayRead (line A) E y)
    (w : (Presentation.Dual.bundle (line A).data).data.Form ⊤ (q+1) q)
    (u : (line A).data.Form ⊤ 0 1) (v : HolOne by')

def hol : Form E 1 := D.holRead (KahlerOne.cycle by' v).val

theorem dual_hol_zero : wedge (D.dual w) (D.hol v) = 0 :=
  D.dual_holRead_zero w (KahlerOne.cycle by' v).val by'

theorem dual_anti_sub_hol :
    wedge (D.dual w) (D.anti u - D.hol v) = wedge (D.dual w) (D.anti u) := by
  rw [← wedgeCLM_apply,map_sub,wedgeCLM_apply,wedgeCLM_apply,D.dual_hol_zero,sub_zero]

end DisplayRead
end
end KT3.SerreTube

#print axioms KT3.SerreTube.readAlt_wedge_hol
#print axioms KT3.SerreTube.DisplayRead.dual_holRead_zero
#print axioms KT3.SerreTube.DisplayRead.hol
#print axioms KT3.SerreTube.DisplayRead.dual_hol_zero
#print axioms KT3.SerreTube.DisplayRead.dual_anti_sub_hol
