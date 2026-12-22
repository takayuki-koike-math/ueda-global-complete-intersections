import DPUpFlagRegular

/-! # §5. Lifting local retractions and proving the immersion property -/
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

omit [T1Space Y] [T1Space X] in
theorem der_left (h : f p = q) (hf : A.RegularAt B f p)
    (g : X → Y) (hg : B.RegularAt A g (f p)) (he : g ∘ f =ᶠ[𝓝 p] id) :
    Function.LeftInverse (der d c g) (der c d f) := by
  subst q
  have hs : g (f p) ∈ c.e.source := (show g (f p) = p from he.eq_of_nhds).symm ▸ c.mem
  rw [der_eq,der_eq]
  exact Chart.deriv_left_inverse ((Atlas.coordinates c.admitted d.admitted c.mem d.mem).mp hf)
    ((Atlas.coordinates d.admitted c.admitted d.mem hs).mp hg) c.mem d.mem he

theorem over_left (h : f p = q) (hf : A.RegularAt B f p)
    (g : X → Y) (hg : B.RegularAt A g (f p)) (he : g ∘ f =ᶠ[𝓝 p] id)
    {z : c.space} (hz : c.proj z = p) :
    lift d c g (lift c d f z) = z := by
  obtain ⟨l,rfl⟩ : z ∈ Set.range c.exceptional := by rw [← c.over_center]; exact hz
  have he' : g q = p := by rw [← h]; exact he.eq_of_nhds
  rw [lift_exc c d f h,lift_exc d c g he',onDir_comp _ _ (der_left c d f h hf g hg he)]

theorem over_inverse (h : f p = q) (hf : A.RegularAt B f p)
    (g : X → Y) (hg : B.RegularAt A g (f p)) (he : g ∘ f =ᶠ[𝓝 p] id)
    {z : c.space} (hz : c.proj z = p) :
    d.atlas.RegularAt c.atlas (lift d c g) (lift c d f z) := by
  obtain ⟨l,rfl⟩ : z ∈ Set.range c.exceptional := by rw [← c.over_center]; exact hz
  rw [lift_exc c d f h]
  have he' : g q = p := by rw [← h]; exact he.eq_of_nhds
  exact regular_exceptional d c g he' (by rwa [← h]) rfl
    (nonzero_image _ _ (der_left c d f h hf g hg he) l)

theorem away_left (g : X → Y) {z : c.space} (hz : c.proj z ≠ p)
    (he : g (f (c.proj z)) = c.proj z) : lift d c g (lift c d f z) = z := by
  symm
  apply away_inj hz
  change c.proj z = c.proj (lift d c g (lift c d f z))
  rw [proj_lift,proj_lift,he]

theorem lift_immersion (h : f p = q) (hf : A.Immersion B f) (ht : Topology.IsClosedEmbedding f) :
    c.atlas.Immersion d.atlas (lift c d f) := by
  intro z
  apply (left_inverse_iff (lift_regular c d f h hf ht z)).mpr
  by_cases hz : c.proj z = p
  · obtain ⟨g,hg,he⟩ := (hf p).retraction
    refine ⟨lift d c g,over_inverse c d f h (hf p).1 g hg he hz,?_⟩
    have he' : g ∘ f =ᶠ[𝓝 (c.proj z)] id := by rwa [hz]
    filter_upwards [(c.regular z).1.eventually he'] with y hy
    by_cases hy' : c.proj y = p
    · exact over_left c d f h (hf p).1 g hg he hy'
    exact away_left c d f g hy' hy
  obtain ⟨g,hg,he⟩ := (hf (c.proj z)).retraction
  refine ⟨lift d c g,?_,?_⟩
  · apply regular_away
    · rw [proj_lift,show g (f (c.proj z)) = c.proj z from he.eq_of_nhds]
      exact hz
    rwa [proj_lift]
  filter_upwards [(c.regular z).1.eventually he,(c.regular z).1.eventually_ne hz] with y hy hy'
  exact away_left c d f g hy' hy

theorem lift_injective (h : f p = q) (hf : A.Immersion B f) (ht : Topology.IsClosedEmbedding f) :
    Function.Injective (lift c d f) := by
  intro z w he
  have hp : c.proj z = c.proj w := ht.injective
    ((proj_lift c d f z).symm.trans ((congrArg d.proj he).trans (proj_lift c d f w)))
  by_cases hz : c.proj z = p
  · obtain ⟨g,hg,hl⟩ := (hf p).retraction
    have hh := congrArg (lift d c g) he
    rwa [over_left c d f h (hf p).1 g hg hl hz,
      over_left c d f h (hf p).1 g hg hl (hp.symm.trans hz)] at hh
  exact away_inj hz hp

end
end KT3.CI.DP.Up

#print axioms KT3.CI.DP.Up.lift_immersion
#print axioms KT3.CI.DP.Up.lift_injective
