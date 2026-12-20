import MixedHolomorphic
import ANNS.ChapterIII.ClosedPluriharmonicForm

/-! # Holomorphic primitives and local exactness of the mixed one-form -/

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

open Step2Flat Set
open scoped ComplexConjugate

section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

private def linearize : Step2Flat.Form E 1 →L[ℝ] (E →L[ℝ] ℂ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℂ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem derivative_symm {α : E → Step2Flat.Form E 1} {x : E}
    (hd : DifferentiableAt ℝ α x) (hc : extDeriv α x = 0) (u v : E) :
    fderiv ℝ (linearize E ∘ α) x u v = fderiv ℝ (linearize E ∘ α) x v u := by
  rw [((linearize E).hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
  have hh := congrArg (fun t : Step2Flat.Form E 2 => t ![u,v]) hc
  rw [extDeriv,ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_two,
    Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_one_smul] at hh
  have h₁ : (0 : Fin 2).removeNth ![u,v] = fun _ => v := by funext j; fin_cases j; rfl
  have h₂ : (1 : Fin 2).removeNth ![u,v] = fun _ => u := by funext j; fin_cases j; rfl
  rw [h₁,h₂,← sub_eq_add_neg] at hh
  exact sub_eq_zero.mp hh

end

variable {Y : TopCat.{0}} [T2Space Y] [CompactSpace Y] {A : Atlas Y} {q : ℕ}
    {b : A.Pure (q+1)} (g : Fundamental.Metric b) (hg : g.Kahler)
    (v : HolOne b) (p : Y) (z : H (q+1)) (hz : z ∈ (b.coord p).target)

include hg hz in
theorem mixed_primitive :
    letI := b.charted
    ∃ F : H (q+1) → ℂ, F z = 0 ∧ ∀ᶠ x in 𝓝 z,
      AnalyticAt ℂ F x ∧ coordinate (b.coord p) (mixed b v) x = dc (skew F) x := by
  let := b.charted
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (b.coord p).open_target z hz
  let L := linearize (H (q+1))
  let θ := L ∘ holCoord b v p
  have hd : ContDiffOn ℝ ∞ (holCoord b v p) (b.coord p).target :=
    ScalarSection.smooth b (cycle b v).val p
  have hs' : ContDiffOn ℝ ∞ θ (Metric.ball z r) := L.contDiff.comp_contDiffOn (hd.mono hs)
  have hclose : ∀ x ∈ Metric.ball z r, ∀ u v, fderiv ℝ θ x u v = fderiv ℝ θ x v u :=
    fun x hx => derivative_symm _
      ((hd.contDiffAt ((b.coord p).open_target.mem_nhds (hs hx))).differentiableAt (by simp))
      (holCoord_closed v p (hs hx) g hg)
  let F := fun x => ∫ᶜ y in Path.segment z x, θ y
  obtain ⟨_,h0,hder⟩ := segment_primitive Metric.isOpen_ball (convex_ball z r) hs' hclose
    (Metric.mem_ball_self hr)
  have hhol : DifferentiableOn ℂ F (Metric.ball z r) := by
    intro y hy
    let l : H (q+1) →L[ℂ] ℂ := {
      toFun := θ y
      map_add' := map_add _
      map_smul' := fun c w => (holCoord_value v p (hs hy) (fun _ => w) c).1
      cont := (θ y).continuous }
    have h : HasFDerivAt F l y := hasFDerivAt_of_restrictScalars ℝ (hder y hy) rfl
    exact h.differentiableAt.differentiableWithinAt
  refine ⟨F,h0,?_⟩
  filter_upwards [Metric.ball_mem_nhds z hr] with y hy
  refine ⟨Oka.Cauchy.analyticOnNhd_of_differentiableOn Metric.isOpen_ball hhol y hy,?_⟩
  ext w
  rw [dc_skew (hder y hy).differentiableAt, (hder y hy).fderiv]
  have hw : θ y (w 0) = holCoord b v p y w :=
    congrArg (holCoord b v p y) (funext fun j => congrArg w (Subsingleton.elim 0 j))
  rw [hw]
  exact (holCoord_value v p (hs hy) w 1).2

include hg hz in
theorem mixed_closed :
    letI := b.charted
    extDeriv (coordinate (b.coord p) (mixed b v)) z = 0 := by
  let := b.charted
  obtain ⟨F,_,hF⟩ := mixed_primitive g hg v p z hz
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hF
  have hc : ContDiffOn ℝ ∞ F (Metric.ball z r) := fun y hy =>
    ((hs hy).1.contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  have he : coordinate (b.coord p) (mixed b v) =ᶠ[𝓝 z] dc (skew F) :=
    hF.mono fun _ h => h.2
  exact he.extDeriv_eq.trans (dc_closed Metric.isOpen_ball (skew_smooth hc) (Metric.mem_ball_self hr))

include hg in
theorem mixedSpace_closed (V : Space g) (p : Y) (z : H (q+1)) (hz : z ∈ (b.coord p).target) :
    letI := b.charted
    extDeriv (coordinate (b.coord p) (mixedSpace g V)) z = 0 :=
  mixed_closed g hg (holomorphic g V) p z hz

end
end KT3.KahlerOne

#print axioms KT3.KahlerOne.mixed_primitive
#print axioms KT3.KahlerOne.mixed_closed
#print axioms KT3.KahlerOne.mixedSpace_closed