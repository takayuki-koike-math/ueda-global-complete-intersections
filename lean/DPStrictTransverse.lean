import DPStrictClosure
import DPStrictDirection

/-! # §2.2. Transversality in the blow-up charts

Compute the derivative in the distinguished chart and then pass to
an arbitrary ambient chart and an arbitrary trivialization of the
exceptional equation. -/
open TopologicalSpace Filter Set
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Strict
noncomputable section
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {p : X} {r m : ℕ}

variable [T1Space X] (c : Center A p r)
    (e f : ProjectiveAtlas.Frame (H (r+1)) r)
    {w : X → H r} {z : c.space}

variable (a : OpenPartialHomeomorph c.space (H m))
    (ha : c.atlas.Admits ⟨m,a⟩)

include ha in
theorem axis_surj (hz : z ∈ (patch c e).source) (h : z ∈ a.source) :
    Function.Surjective (fderiv ℂ (equations c e e ∘ a.symm) (a z)) := by
  let d := patch c e
  have ha' : AnalyticAt ℂ (a ∘ d.symm) (d z) :=
    (Atlas.good_iff (admitted_patch c e) hz).mp (good_chart ha h)
  have hb : AnalyticAt ℂ (equations c e e ∘ a.symm) ((a ∘ d.symm) (d z)) := by
    rw [Function.comp_apply,d.left_inv hz]
    exact (Atlas.good_iff ha h).mp (good_equations c e e hz)
  have hr : (equations c e e ∘ a.symm) ∘ (a ∘ d.symm) =ᶠ[𝓝 (d z)]
      (Slice.first r 1 : H (r+1) → H r) := by
    filter_upwards [d.open_target.eventually_mem (d.map_source hz),
      (d.tendsto_symm hz).eventually (a.open_source.eventually_mem h)] with y hy hy'
    simp only [Function.comp_apply,a.left_inv hy',residual_coord]
    rw [show patch c e (d.symm y) = y from d.right_inv hy]
  have hd := hr.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ hb.differentiableAt ha'.differentiableAt,
    Function.comp_apply,d.left_inv hz,(Slice.first r 1).hasFDerivAt.fderiv] at hd
  intro y
  exact ⟨fderiv ℂ (a ∘ d.symm) (d z) (Slice.incl r 1 y),
    (DFunLike.congr_fun hd _).trans (Slice.first_incl y)⟩

def changeFactor (z : c.space) := lead e (normalized (lead f) (c.direction z))

theorem change_good (hz : z ∈ (patch c f).source) :
    c.atlas.Good (changeFactor c e f) z :=
  ((good_normalized (basis r) f (p := c.direction z) hz.2).comp
    (F := c.direction) (c.direction_regular hz.1)).postcomp ((lead e).analyticAt _)

theorem normalized_change (hz : z ∈ (patch c e).source) :
    normalized (lead f) (c.direction z) =
      changeFactor c e f z • normalized (lead e) (c.direction z) :=
  congrArg Subtype.val (generator_change (e := f) (d := e) (p := c.direction z) hz.2)

theorem change_ne (he : z ∈ (patch c e).source) (hf : z ∈ (patch c f).source) :
    changeFactor c e f z ≠ 0 := by
  intro h
  apply normalized_ne_zero (lead f) (c.direction z) hf.2
  rw [normalized_change c e f he,h,zero_smul]

theorem change_equations (g : ProjectiveAtlas.Frame (H (r+1)) r)
    (he : z ∈ (patch c e).source) :
    equations c g f z = changeFactor c e f z • equations c g e z := by
  unfold equations
  rw [normalized_change c e f he,map_smul]

include ha in
theorem transverse (hf : z ∈ (patch c f).source) (h : z ∈ a.source)
    (hz : equations c e f z = 0) :
    Function.Surjective (fderiv ℂ (equations c e f ∘ a.symm) (a z)) := by
  have he := meeting c e f hf hz
  have h0 : equations c e e z = 0 := (tangent_iff c e e he).mpr ((tangent_iff c e f hf).mp hz)
  have hc : AnalyticAt ℂ (changeFactor c e f ∘ a.symm) (a z) :=
    (Atlas.good_iff ha h).mp (change_good c e f hf)
  have hs : AnalyticAt ℂ (equations c e e ∘ a.symm) (a z) :=
    (Atlas.good_iff ha h).mp (good_equations c e e he)
  have hv : equations c e f ∘ a.symm =ᶠ[𝓝 (a z)]
      ((changeFactor c e f ∘ a.symm) • (equations c e e ∘ a.symm)) := by
    filter_upwards [(a.tendsto_symm h).eventually
      ((patch c e).open_source.eventually_mem he)] with t ht
    exact change_equations c e f e ht
  have hd := hc.differentiableAt.hasFDerivAt.smul hs.differentiableAt.hasFDerivAt
  rw [hv.fderiv_eq,hd.fderiv]
  intro y
  obtain ⟨v,hv'⟩ := axis_surj c e a ha he h ((changeFactor c e f z)⁻¹ • y)
  refine ⟨v,?_⟩
  change changeFactor c e f (a.symm (a z)) • fderiv ℂ (equations c e e ∘ a.symm) (a z) v +
    fderiv ℂ (changeFactor c e f ∘ a.symm) (a z) v • equations c e e (a.symm (a z)) = y
  rw [a.left_inv h,h0,smul_zero,add_zero,hv',smul_inv_smul₀ (change_ne c e f he hf)]

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.axis_surj
#print axioms KT3.CI.DP.Strict.change_good
#print axioms KT3.CI.DP.Strict.normalized_change
#print axioms KT3.CI.DP.Strict.change_ne
#print axioms KT3.CI.DP.Strict.change_equations
#print axioms KT3.CI.DP.Strict.transverse
