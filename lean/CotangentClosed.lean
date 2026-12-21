import CotangentFiber
import MixedHolomorphic
import RealPotentialSegment

/-! # Local closedness of cotangent coordinates in an arbitrary atlas chart -/
namespace KT3.Covectors
open CategoryTheory TopologicalSpace Filter Topology
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation Bidegree
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X : TopCat.{0}} {A : Atlas X} {n : ℕ} (b : A.Pure n)

open KT3.KahlerOne KT3.SerreTube KT3.StructureDual ANNS.ScalarExteriorProduct ANNS.ChartScalarReconstruction
open ANNS.ManifoldExteriorDerivative
variable (c : OpenPartialHomeomorph X (H n)) (hc : A.Admits ⟨n,c⟩)
    (v : HolOne b)

def localOne (z : H n) := reader b c hc (c.symm z) (v.val ⟨c.symm z,trivial⟩)

def inside : (Forms A).Inside ⊤ := ⟨display c hc,le_top⟩

def realOne := pullLocal (id : H n → H n) 1 ((cycle b v).val.val (inside c hc) 0)

theorem real_smooth : ContDiffOn ℝ ∞ (realOne b c hc v) c.target :=
  pullLocal_smooth 1 ((cycle b v).val.val (inside c hc) 0) c.open_target contDiffOn_id
    (fun _ hz => ⟨hz,c.map_target hz⟩)

theorem real_value {z : H n} (hz : z ∈ c.target) :
    (localOne b c hc v z).restrictScalars ℝ = ConvexPrimitive.read (realOne b c hc v z) := by
  ext w
  change reader b c hc (c.symm z) _ w = realOne b c hc v z (fun _ => w)
  rw [value b c hc v (c.map_target hz)]
  refine (read_realize (Presentation.Form.point_degree (cycle b v).val (display c hc)
    (c.map_target hz) (by trivial) 0) w).trans ?_
  rw [Presentation.Form.point_eq (cycle b v).val (display c hc) le_top (c.map_target hz)]
  have he : realOne b c hc v (c (c.symm z)) = realOne b c hc v z := by rw [c.right_inv hz]
  rw [← he,realOne,pullLocal,FormPullback.pullback,fderiv_id]
  rfl

variable [T2Space X] [CompactSpace X] (g : Fundamental.Metric b) (hg : g.Kahler)

include hg in
theorem real_closed {z : H n} (hz : z ∈ c.target) : extDeriv (realOne b c hc v) z = 0 := by
  let a := inside c hc
  let T := IsUnitaryFlat.trivial A 1
  have he : IsUnitaryFlat.adapted a.val () = a.val := by
    unfold IsUnitaryFlat.adapted
    congr 1
    exact inf_eq_left.mpr le_top
  have hm := T.identity_matrix a.val ()
  rw [he] at hm
  have hd := Hodge.DeRham.D_column T.metric (a := a) hm
    ((Forms A).asMixed ⊤ 1 0 (cycle b v).val) 0
  rw [(KahlerClosed.one_form g hg (cycle b v)).1] at hd
  have ht : Bidegree.d (Bidegree.direction a.val.domain) ((cycle b v).val.val a 0) = 0 := hd.symm
  change extDeriv (pullLocal id 1 ((cycle b v).val.val a 0)) z = 0
  rw [pullLocal_d _ _ contDiffAt_id
    (show z ∈ a.val.domain from ⟨hz,c.map_target hz⟩),ht]
  ext w
  rw [pullLocal,FormPullback.pullback,map_zero,map_zero]
  rfl

include hg in
theorem analytic_closed {z : H n} (hz : z ∈ c.target) :
    AnalyticAt ℂ (localOne b c hc v) z ∧
      ∀ u w, fderiv ℂ (localOne b c hc v) z u w = fderiv ℂ (localOne b c hc v) z w u := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp c.open_target z hz
  obtain ⟨f,_,_,hd⟩ := ConvexPrimitive.normalized Metric.isOpen_ball (convex_ball z r)
    ((real_smooth b c hc v).mono hs) (fun _ hy => real_closed b c hc v g hg (hs hy))
    (Metric.mem_ball_self hr)
  have hf (y : H n) (hy : y ∈ Metric.ball z r) :
      HasFDerivAt f (localOne b c hc v y) y :=
    hasFDerivAt_of_restrictScalars ℝ (hd y hy) (real_value b c hc v (hs hy))
  have ha : AnalyticAt ℂ f z := Oka.Cauchy.analyticOnNhd_of_differentiableOn Metric.isOpen_ball
    (fun y hy => (hf y hy).differentiableAt.differentiableWithinAt) z (Metric.mem_ball_self hr)
  have he : fderiv ℂ f =ᶠ[𝓝 z] localOne b c hc v := by
    filter_upwards [Metric.ball_mem_nhds z hr] with y hy using (hf y hy).fderiv
  refine ⟨ha.fderiv.congr he,?_⟩
  rw [← he.fderiv_eq]
  exact (ha.contDiffAt (n := ∞)).isSymmSndFDerivAt (by simp)

end
end KT3.Covectors
#print axioms KT3.Covectors.real_value
#print axioms KT3.Covectors.real_closed
#print axioms KT3.Covectors.analytic_closed
