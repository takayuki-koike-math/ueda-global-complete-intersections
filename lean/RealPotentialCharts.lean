import RealPotentialConvex

/-! # Real primitives agree up to locally constant functions on all overlaps -/

namespace KT3.LaurentFamily.Potential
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

open KahlerOne
variable {Y : TopCat.{0}} [T2Space Y] [CompactSpace Y] {A : Atlas Y} {q : ℕ}
    {b : A.Pure (q+1)} (g : Fundamental.Metric b) (η : Space g)
    {J : Type} {O : J → Opens Y}

def Local (U : Opens Y) (f : Y → ℝ) : Prop :=
  letI := b.charted
  ∀ t y, y ∈ U → y ∈ (b.coord t).source →
    ContDiffAt ℝ ∞ (f ∘ (b.coord t).symm) (b.coord t y) ∧
    dc (fun z => HodgeGauge.factor * (f ((b.coord t).symm z) : ℂ)) (b.coord t y) =
      coordinate (b.coord t) (mixedSpace g η) (b.coord t y)

def Chart (b : A.Pure (q+1)) (U : Opens Y) : Prop :=
  ∃ p : Y, (U : Set Y) ⊆ (b.coord p).source ∧
    Convex ℝ (b.coord p '' (U : Set Y)) ∧ (U : Set Y).Nonempty

theorem scaled_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun z => HodgeGauge.factor * (f z : ℂ)) x :=
  contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x h)

theorem local_exists (hg : g.Kahler) {U : Opens Y} (h : Chart b U) :
    ∃ f : Y → ℝ, Local g η U f := by
  let := b.charted
  let := b.real ∞
  obtain ⟨p,hp,hv,z,hz⟩ := h
  let d := b.coord p
  have ho : IsOpen (d '' (U : Set Y)) := d.isOpen_image_of_subset_source U.isOpen hp
  have hs : d '' (U : Set Y) ⊆ d.target := image_subset_iff.mpr (fun _ hu => d.map_source (hp hu))
  obtain ⟨f,_,hf,hd⟩ := convex_primitive g η hg p ho hv hs (mem_image_of_mem d hz)
  refine ⟨f ∘ d,?_⟩
  intro t y hy ht
  let c := b.coord t
  let φ := c.symm.trans d
  have hc := ScalarSection.smooth_coord b t
  have he := ScalarSection.smooth_coord b p
  have hφ : c y ∈ φ.source := ⟨c.map_source ht,by change c.symm (c y) ∈ d.source; rw [c.left_inv ht]; exact hp hy⟩
  have hφ' := (SmoothChartLocalLp.transition_smooth c d hc he).contDiffAt
    (φ.open_source.mem_nhds hφ)
  have hm : φ (c y) ∈ d '' (U : Set Y) := by
    change d (c.symm (c y)) ∈ _
    rw [c.left_inv ht]
    exact mem_image_of_mem d hy
  have ha := hf.contDiffAt (ho.mem_nhds hm)
  refine ⟨ha.comp _ hφ',?_⟩
  change dc ((fun w => HodgeGauge.factor * (f w : ℂ)) ∘ φ) (c y) =
    coordinate c (mixedSpace g η) (c y)
  rw [dc_pull (hφ'.differentiableAt (by simp)) ((scaled_smooth ha).differentiableAt (by simp)),
    hd _ hm,coordinate_transition c d hc he _ hφ]

variable {g η}

theorem Local.difference {U V : Opens Y} {f h : Y → ℝ}
    (hu : Local g η U f) (hv : Local g η V h) :
    IsLocallyConstant (fun y : ↥((U : Set Y) ∩ V) => h y.val - f y.val) := by
  let := b.charted
  intro s
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨x,hx⟩ hs
  let c := b.coord x
  have hc : x ∈ c.source := b.mem x
  let a := fun y => HodgeGauge.factor * (h (c.symm y) : ℂ)
  let d := fun y => HodgeGauge.factor * (f (c.symm y) : ℂ)
  have hn : ∀ᶠ y in 𝓝 (c x), DifferentiableAt ℝ (a-d) y ∧ fderiv ℝ (a-d) y = 0 := by
    have hn' := (c.continuousAt_symm (c.map_source hc)).eventually
      (show ∀ᶠ p in 𝓝 (c.symm (c x)), p ∈ U ∧ p ∈ V from by
        rw [c.left_inv hc]
        exact (U.isOpen.inter V.isOpen).mem_nhds hx)
    filter_upwards [hn', c.open_target.mem_nhds (c.map_source hc)] with y hy hy'
    have h₁ := hu x (c.symm y) hy.1 (c.map_target hy')
    have h₂ := hv x (c.symm y) hy.2 (c.map_target hy')
    have he : b.coord x (c.symm y) = y := c.right_inv hy'
    rw [he] at h₁ h₂
    have ha : DifferentiableAt ℝ a y := (scaled_smooth h₂.1).differentiableAt (by simp)
    have hd : DifferentiableAt ℝ d y := (scaled_smooth h₁.1).differentiableAt (by simp)
    refine ⟨ha.sub hd,(ha.hasFDerivAt.sub hd.hasFDerivAt).fderiv.trans ?_⟩
    rw [sub_eq_zero,← dc_linear,← dc_linear d]
    exact congrArg _ (h₂.2.trans h₁.2.symm)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hn
  have he {w : H (q+1)} (hw : w ∈ Metric.ball (c x) r) := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (c x) r).isPreconnected
    (show DifferentiableOn ℝ (a-d) (Metric.ball (c x) r) from
      fun _ hy => (hb hy).1.differentiableWithinAt)
    (fun _ hy => (hb hy).2) hw (Metric.mem_ball_self hr)
  have hn' := (c.continuousAt hc).eventually (Metric.ball_mem_nhds (c x) hr)
  have ht := continuous_subtypeVal.continuousAt (x := (⟨x,hx⟩ : ↥((U : Set Y) ∩ V)))
  filter_upwards [ht.eventually (hn'.and (c.open_source.mem_nhds hc))] with y hy
  have he' := he hy.1
  simp only [Pi.sub_apply,a,d,c.left_inv hy.2,c.left_inv hc,← mul_sub,← Complex.ofReal_sub] at he'
  have he'' : h y.val - f y.val = h x - f x :=
    Complex.ofReal_injective (mul_left_cancel₀ HodgeGauge.factor_ne he')
  change h y.val - f y.val ∈ s
  rw [he'']
  exact hs

variable (g)
theorem exists_differential (hg : g.Kahler) (η : Space g) (c : ∀ j, Chart b (O j)) :
    ∃ D : Potential O, Differential g η D := by
  choose p hp using fun j => local_exists g η hg (c j)
  exact ⟨⟨p,fun i j => (hp i).difference (hp j)⟩,hp⟩

end
end KT3.LaurentFamily.Potential

#print axioms KT3.LaurentFamily.Potential.local_exists
#print axioms KT3.LaurentFamily.Potential.Local.difference
#print axioms KT3.LaurentFamily.Potential.exists_differential
