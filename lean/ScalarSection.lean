import ExteriorPullChange
import ScalarPull
import ANNS.ChapterIII.SerreBeta
import PanelHol

/-! # Scalar forms in the smooth tangent bundle of the complex atlas -/

namespace KT3.KahlerOne
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ManifoldExteriorDerivative ANNS.ChartScalarReconstruction
open StructureDual SerreTube
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {Y : TopCat.{0}} {A : Atlas Y} {n p r : ℕ} (b : A.Pure n)

namespace ScalarSection
variable (v : (Forms A).Form ⊤ p r) (t : Y)

def display : (Forms A).Inside ⊤ :=
  ⟨⟨⟨_,b.coord t⟩,b.admitted t,⊤,(Forms A).localFrame (),
    ⟨(b.coord t).source,(b.coord t).open_source⟩,fun _ h => h,le_top⟩,le_top⟩

theorem smooth_coord :
    letI := b.charted
    b.coord t ∈ IsManifold.maximalAtlas 𝓘(ℝ,H n) ∞ Y := by
  let := b.charted
  let := b.real ∞
  exact IsManifold.subset_maximalAtlas ((b.mem_atlas).mpr (b.admitted t))

def branch : letI := b.charted; LocalBranch (H n) Y 1 := by
  let := b.charted
  exact {
    c := b.coord t
    hc := smooth_coord b t
    T := (b.coord t).target
    openT := (b.coord t).open_target
    target := Set.Subset.rfl
    value := pullLocal id 1 (v.val (display b t) 0)
    smooth := pullLocal_smooth 1 (v.val (display b t) 0) (b.coord t).open_target contDiffOn_id
      (fun _ hz => ⟨hz,(b.coord t).map_target hz⟩) }

theorem agrees (d : Y) :
    letI := b.charted
    (branch b v t).Agrees (branch b v d) := by
  let := b.charted
  let := b.real ∞
  intro z hz hx
  let c := b.coord t
  let e := b.coord d
  let τ := c.symm.trans e
  let y := c.symm z
  have hz' : z ∈ c.target := hz
  have hy : y ∈ e.source := hx.1
  have ht : z ∈ τ.source := ⟨hz',hy⟩
  have hd : DifferentiableAt ℝ τ z :=
    ((SmoothChartLocalLp.transition_smooth c e (smooth_coord b t) (smooth_coord b d)).contDiffAt
      (τ.open_source.mem_nhds ht)).differentiableAt (by simp)
  have he : (display b t).val.coefficient (display b d).val 0 0 y = 1 := by
    let F := (Forms A).localFrame ()
    have h : y ∈ (Forms A).U () := trivial
    change F.read y (F.write y (Pi.single 0 1)) 0 = 1
    rw [F.read_write h,Pi.single_eq_same]
  have H := pullLocal_change (V := line A) 1 v (display b t) (display b d)
    (x := y) (φ := id) (ψ := id) (c.map_target hz') hy differentiableAt_id differentiableAt_id
    hd (c.right_inv hz').symm EventuallyEq.rfl
  rw [he,one_smul] at H
  exact H

def realize : letI := b.charted; Section (E := H n) (M := Y) 1 := by
  let := b.charted
  exact LocalBranch.glue (branch b v)

theorem at_point {y : Y} (hy : y ∈ (b.coord t).source) :
    letI := b.charted
    coordinate (b.coord t) (realize b v) (b.coord t y) =
      Bidegree.Frame.realize 1 (Presentation.Form.point v (display b t).val y 0) := by
  let := b.charted
  refine (LocalBranch.coordinate_glue (branch b v) (agrees b v) t
    ((b.coord t).map_source hy)).trans ?_
  rw [Presentation.Form.point_eq _ _ (display b t).property hy]
  change pullLocal id 1 (v.val (display b t) 0) (b.coord t y) = _
  rw [pullLocal,FormPullback.pullback,fderiv_id]
  rfl

theorem smooth :
    letI := b.charted
    ContDiffOn ℝ ∞ (coordinate (b.coord t) (realize b v)) (b.coord t).target := by
  let := b.charted
  exact (branch b v t).smooth.congr fun _ hz =>
    LocalBranch.coordinate_glue (branch b v) (agrees b v) t hz

theorem ext {f g : letI := b.charted; Section (E := H n) (M := Y) 1}
    (h : letI := b.charted; ∀ y, coordinate (b.coord y) f (b.coord y y) =
      coordinate (b.coord y) g (b.coord y y)) : f = g := by
  let := b.charted
  funext y
  have hy : y ∈ (b.coord y).source := mem_chart_source _ _
  rw [← section_coordinate _ (smooth_coord b y) f hy,
    ← section_coordinate _ (smooth_coord b y) g hy]
  exact congrArg (fun u : Step2Flat.Form (H n) 1 => u.compContinuousLinearMap
    (mfderiv 𝓘(ℝ,H n) 𝓘(ℝ,H n) (b.coord y) y)) (h y)

def linear : letI := b.charted
    (Forms A).Form ⊤ p r →ₗ[ℂ] Section (E := H n) (M := Y) 1 := by
  let := b.charted
  refine { toFun := realize b, map_add' := ?_, map_smul' := ?_ }
  · intro u w
    apply ext b
    intro y
    have hy : y ∈ (b.coord y).source := mem_chart_source _ _
    change _ = coordinate (b.coord y) (realize b u) (b.coord y y) +
      coordinate (b.coord y) (realize b w) (b.coord y y)
    rw [at_point b _ _ hy,at_point b _ _ hy,at_point b _ _ hy,
      Presentation.Form.point_add,map_add]
  · intro z u
    apply ext b
    intro y
    have hy : y ∈ (b.coord y).source := mem_chart_source _ _
    change _ = z • coordinate (b.coord y) (realize b u) (b.coord y y)
    rw [at_point b _ _ hy,at_point b _ _ hy,Presentation.Form.point_smul,map_smul]

end ScalarSection


end
end KT3.KahlerOne

#print axioms KT3.KahlerOne.ScalarSection.at_point
#print axioms KT3.KahlerOne.ScalarSection.smooth
#print axioms KT3.KahlerOne.ScalarSection.linear