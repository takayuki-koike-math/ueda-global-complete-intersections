import DPUpFlag

/-! # §5. Holomorphicity of the lifted map in arbitrary point coordinates -/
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

namespace KT3.CI.DP.Up
noncomputable section
variable {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
    {A : Atlas Y} {B : Atlas X} {p : Y} {q : X} {n m : ℕ}
variable (c : Center A p n) (d : Center B q m) (f : Y → X)

variable [T1Space Y] [T1Space X]

theorem projective_regular (h : f p = q) (hf : A.RegularAt B f p)
    {z : c.space} (hz : c.proj z = p)
    (hne : ∀ v ∈ (c.direction z).submodule, v ≠ 0 → der c d f v ≠ 0) :
    c.atlas.RegularAt (standard m) (d.direction ∘ lift c d f) z := by
  have hi : z ∈ c.inner.source := c.in_inner.mpr (hz.symm ▸ c.mem)
  have hu : c.e (c.proj z) = 0 := (c.eq_iff (c.in_inner.mp hi)).mpr hz
  have hzero : trans c d f 0 = 0 := by
    rw [trans,Function.comp_apply,Function.comp_apply,c.origin,h,d.zero]
  obtain ⟨L,hL,h0,he⟩ := matrix_factor (analytic c d f h hf) hzero
  have hl : c.atlas.Good (fun w ↦ L (c.e (c.proj w))) z :=
    ((c.good (c.in_inner.mp hi)).comp (c.regular z)).postcomp
      (show AnalyticAt ℂ L (c.e (c.proj z)) by rwa [hu])
  obtain ⟨e,hz'⟩ := (Tautological.coordinates (basis n)).cover (c.direction z)
  have hv := (good_normalized (basis n) e hz').comp (c.direction_regular hi)
  apply mk_regular (basis m) (hl.clm_apply hv)
  · change L (c.e (c.proj z)) (normalized (lead e) (c.direction z)) ≠ 0
    rw [hu,h0]
    exact hne _ (generator e (c.direction z)).property (normalized_ne_zero _ _ hz')
  · filter_upwards [c.inner.open_source.eventually_mem hi] with y hy
    exact line_factor c d f h h0 he hy (generator e (c.direction y)).property

theorem regular_exceptional (h : f p = q) (hf : A.RegularAt B f p)
    {z : c.space} (hz : c.proj z = p)
    (hne : ∀ v ∈ (c.direction z).submodule, v ≠ 0 → der c d f v ≠ 0) :
    c.atlas.RegularAt d.atlas (lift c d f) z := by
  have hf' : A.RegularAt B f (c.proj z) := by rwa [hz]
  have hg := hf'.comp (c.regular z)
  have hs : f (c.proj z) ∈ d.e.source := by rw [hz,h]; exact d.mem
  have ht : ∀ᶠ y in 𝓝 z, lift c d f y ∈ d.inner.source := by
    filter_upwards [hg.1.eventually (d.e.open_source.eventually_mem hs)] with y hy
    exact d.in_inner.mpr (by rwa [proj_lift])
  apply (d.cover.into_patch (i := true) ht.self_of_nhds ht).mpr
  refine (Tautological.regular_iff (basis m)).mpr ⟨projective_regular c d f h hf hz hne,?_⟩
  apply ((d.good hs).comp (F := f ∘ c.proj) hg).congr
  exact Eventually.of_forall fun y =>
    ((d.chart_proj _).trans (congrArg d.e (proj_lift c d f y))).symm

theorem regular_away {z : c.space} (hz : f (c.proj z) ≠ q)
    (hf : A.RegularAt B f (c.proj z)) : c.atlas.RegularAt d.atlas (lift c d f) z := by
  apply ((d.lift_outside hz).comp (F := f ∘ c.proj) (hf.comp (c.regular z))).congr
  filter_upwards [(hf.comp (c.regular z)).1.eventually_ne hz] with y hy
  change d.outer.symm (f (c.proj y)) = _
  rw [← proj_lift c d f y]
  exact d.outer.left_inv (d.in_outer.mpr (by rwa [proj_lift]))

omit [T1Space Y] [T1Space X] in
theorem der_inj (h : f p = q) (hf : A.Immersion B f) : Function.Injective (der c d f) := by
  rw [der_eq]
  have hs : f p ∈ d.e.source := h.symm ▸ d.mem
  exact (immersionAt_iff (hf p).1 c.admitted d.admitted c.mem hs).mp (hf p)

theorem lift_regular (h : f p = q) (hf : A.Immersion B f) (ht : Topology.IsClosedEmbedding f) :
    c.atlas.Regular d.atlas (lift c d f) := by
  intro z
  by_cases hz : c.proj z = p
  · exact regular_exceptional c d f h (hf p).1 hz
      (fun _ _ hv => (map_ne_zero_iff _ (der_inj c d f h hf)).mpr hv)
  exact regular_away c d f (fun he => hz (ht.injective (he.trans h.symm))) (hf _).1

end
end KT3.CI.DP.Up

#print axioms KT3.CI.DP.Up.regular_exceptional
#print axioms KT3.CI.DP.Up.lift_regular
