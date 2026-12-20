import ANNS.ChapterIII.UedaParameter
import ANNS.ChapterIII.UedaComparison

open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 220000
namespace KT3.Phases
noncomputable section
variable {X : TopCat.{0}} {I : Type} {U : I → Opens X}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Inner cover estimates, uniform over all components of all overlaps. -/
def Vanishes (a : ℕ → Edges U Torus) (b : I → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Residual U (transition (a n)) (fun i _ => b i) ε

theorem residual_triangle {t u v b c : ℂ} {δ : ℝ}
    (ht : ‖t‖ = 1) (hu : ‖u-b‖ ≤ δ) (hv : ‖v-c‖ ≤ δ)
    (h : ‖t*v-u‖ ≤ δ) : ‖t*c-b‖ ≤ 3*δ := by
  have e : t*c-b = t*(c-v) + (t*v-u) + (u-b) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have hh := norm_add_le (t*(c-v)) (t*v-u)
  rw [norm_mul,ht,one_mul,norm_sub_rev c v] at hh
  linarith

theorem of_sections (a : ℕ → Edges U Torus) (b : I → ℂ) (h : ℕ → I → X → ℂ)
    (hc : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i, ∀ x ∈ U i, ‖h n i x - b i‖ ≤ ε)
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Residual U (transition (a n)) (h n) ε) :
    Vanishes a b := by
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  filter_upwards [hc _ hp,hr _ hp] with n hl hg
  intro i j x hi hj
  exact (residual_triangle (unitary (a n) i j x hi hj) (hl i x hi) (hl j x hj)
    (hg i j x hi hj)).trans (by linarith)

def phases (b : I → ℂ) (hb : ∀ i, ‖b i‖ = 1) (i : I) : Torus :=
  Additive.ofMul (⟨b i,mem_sphere_zero_iff_norm.mpr (hb i)⟩ : Circle)

theorem Vanishes.adjusted {a : ℕ → Edges U Torus} {b : I → ℂ} (h : Vanishes a b)
    (hb : ∀ i, ‖b i‖ = 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i j x, x ∈ U i → x ∈ U j →
      ‖transition (adjust (a n) (phases b hb)) i j x - 1‖ ≤ ε := by
  filter_upwards [h ε hε] with n hn
  intro i j x hi hj
  rw [adjust_norm _ _ i j x hi hj]
  exact hn i j x hi hj

variable [CompactSpace X] [T2Space X] (A : ComplexGeometry.Atlas X)
  {a : ℕ → Edges U Torus} {b : I → ℂ}

/- One sequence of small real lifts on a tail. The same lifts work
simultaneously for every real-linear coordinate map. -/
include A in
theorem Vanishes.real_lifts (h : Vanishes a b) (hb : ∀ i, ‖b i‖ = 1)
    (hu : iSup U = ⊤) (ha : ∀ n, Cech.Closed (a n)) :
    ∃ r : ℕ → Cech.Class X ℝ,
      (∀ᶠ n in atTop, onClass X turn (r n) = Cech.classOf hu (a n) (ha n)) ∧
      ∀ φ : Cech.Class X ℝ →ₗ[ℝ] F, Tendsto (fun n => φ (r n)) atTop (𝓝 0) := by
  let w := phases b hb
  let d n := lift (adjust (a n) w)
  have hd : ∀ᶠ n in atTop, Cech.Closed (d n) := by
    filter_upwards [h.adjusted hb 1 zero_lt_one] with n hn
    exact lift_closed (adjust_closed (ha n) w) hn
  let r n := if k : Cech.Closed (d n) then Cech.classOf hu (d n) k else 0
  refine ⟨r,?_,?_⟩
  · filter_upwards [hd] with n hn
    rw [show r n = Cech.classOf hu (d n) hn from dite_eq_left hn]
    exact (lift_class hu (adjust_closed (ha n) w) hn).trans (adjust_class hu (ha n) w)
  · intro φ
    obtain ⟨K,hK,hbound⟩ := coordinates_bound A hu φ
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let δ := ε / (K+1)
    have hδ : 0 < δ := by unfold δ; positivity
    filter_upwards [hd,h.adjusted hb δ hδ] with n hn hs
    have hsmall : Cech.Small (d n) δ := by
      intro i j x hi hj
      unfold d
      rw [lift_value _ _ _ _ hi hj]
      have hz := (angle_bound (Transition.value (adjust (a n) w) i j x)).trans (hs i j x hi hj)
      linarith
    rw [dist_zero_right,show r n = Cech.classOf hu (d n) hn from dite_eq_left hn]
    have he : (K+1)*δ = ε := by unfold δ; field_simp
    exact lt_of_le_of_lt (hbound _ hn δ hδ.le hsmall) (by linarith)

include A in
theorem Vanishes.class_limit (h : Vanishes a b) (hb : ∀ i, ‖b i‖ = 1)
    (hu : iSup U = ⊤) (ha : ∀ n, Cech.Closed (a n))
    (e : Cech.Class X ℝ ≃ₗ[ℝ] F) {D : ℝ} (hD : Larger e.toLinearMap D) :
    letI := unitaryMetric A e hD
    Tendsto (fun n => Cech.classOf hu (a n) (ha n)) atTop (𝓝 0) := by
  let := unitaryMetric A e hD
  obtain ⟨r,hr,hs⟩ := h.real_lifts (F := F) A hb hu ha
  have ht := ((parameter_continuous A e hD 0).tendsto 0).comp (hs e.toLinearMap)
  rw [show parameter e 0 0 = 0 by simp [parameter]] at ht
  apply ht.congr'
  filter_upwards [hr] with n hn
  change parameter e 0 (e (r n)) = _
  rw [parameter,e.symm_apply_apply,zero_add,hn]

end
end KT3.Phases

#print axioms KT3.Phases.of_sections
#print axioms KT3.Phases.Vanishes.adjusted
#print axioms KT3.Phases.Vanishes.real_lifts
#print axioms KT3.Phases.Vanishes.class_limit
