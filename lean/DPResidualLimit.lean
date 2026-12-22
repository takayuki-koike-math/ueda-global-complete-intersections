import DPResidualOnto

/-! # No extra common zeros over the center -/
open TopologicalSpace Filter Set CategoryTheory
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7800
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Strict
noncomputable section
variable {r m n : ℕ}

variable {X : Type} [TopologicalSpace X] [T1Space X] {A : Atlas X} {p : X}
    (c : Center A p r) (f : ProjectiveAtlas.Frame (H (r+1)) r)
    (B : H (r+1) → H (r+1) →L[ℂ] H m) {z : c.space}

/-- On the exceptional divisor the pair is a submersion. Its open image
contains (0,t) with t nonzero in every neighborhood of the given point. -/
theorem residual_limit (hz : z ∈ (patch c f).source) (hp : c.proj z = p)
    (hb : AnalyticAt ℂ B 0) (hs : Function.Surjective (B 0)) (h0 : residual c f B z = 0) :
    ∃ᶠ y in 𝓝 z, c.proj y ≠ p ∧ residual c f B y = 0 := by
  let a := patch c f
  let g := pair c f B ∘ a.symm
  have hg : AnalyticAt ℂ g (a z) :=
    (Atlas.good_iff (admitted_patch c f) hz).mp (good_pair c f B hz hp hb)
  have ho := hg.hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr
    (pair_onto c f B hz hp hb hs h0 a (admitted_patch c f) hz))
  have e : g (a z) = (0,0) := by
    rw [show g (a z) = pair c f B z from congrArg (pair c f B) (a.left_inv hz)]
    exact Prod.ext h0 ((exceptional_iff c f hz).mpr hp)
  rw [e] at ho
  intro hn
  have hh : ∀ᶠ x in 𝓝 ((0,0) : H m × ℂ), x.2 ≠ 0 → x.1 ≠ 0 := by
    rw [← ho,eventually_map]
    filter_upwards [(a.tendsto_symm hz).eventually (hn.and (a.open_source.eventually_mem hz))]
      with v hv ht hv'
    exact hv.1 ⟨mt (exceptional_iff c f hv.2).mpr ht,hv'⟩
  have ht : Tendsto (fun t : ℂ => ((0 : H m),t)) (𝓝[≠] 0) (𝓝 (0,0)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨t,ht',hf⟩ := ((show ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 from self_mem_nhdsWithin).and
    (ht.eventually hh)).exists
  exact hf ht' rfl

theorem residual_onto (hz : z ∈ (patch c f).source) (hp : c.proj z = p)
    (hb : AnalyticAt ℂ B 0) (hs : Function.Surjective (B 0)) (h0 : residual c f B z = 0)
    (a : OpenPartialHomeomorph c.space (H n)) (ha : c.atlas.Admits ⟨n,a⟩)
    (h : z ∈ a.source) :
    Function.Surjective (fderiv ℂ (residual c f B ∘ a.symm) (a z)) := by
  let P := ContinuousLinearMap.fst ℂ (H m) ℂ
  have hD := P.hasFDerivAt.comp (a z)
    ((Atlas.good_iff ha h).mp (good_pair c f B hz hp hb)).differentiableAt.hasFDerivAt
  change HasFDerivAt (residual c f B ∘ a.symm) _ (a z) at hD
  rw [hD.fderiv]
  intro v
  obtain ⟨w,hw⟩ := pair_onto c f B hz hp hb hs h0 a ha h (v,0)
  exact ⟨w,congrArg P hw⟩

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.residual_limit
#print axioms KT3.CI.DP.Strict.residual_onto
