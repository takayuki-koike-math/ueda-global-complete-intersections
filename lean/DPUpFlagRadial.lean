import DPUpFlagMap
import DPCanonicalFano

/-! # §5. Pullback of the reduced exceptional equation

In the matrix factorization of the downstairs map, apply the matrix to a
normalized representative of the source line. Its target pivot coordinate
is a unit. Thus the pullback has multiplicity exactly one. -/
open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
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
open AnalyticGeometry
attribute [local instance] OrderedCech.has_ext

variable {Y X : TopCat.{0}} [T2Space Y] [T2Space X]
    {A : Atlas Y} {B : Atlas X} {p : Y} {q : X} {n m : ℕ}
    (c : Center A p n) (d : Center B q m)
    (f : Y → X)

open Blow Blow.Radial HolBundle HolBundle.Line AnalyticGeometry.Adjunction

theorem radial_coordinate (a : Fin (n+1)) {y : c.space} (hy : y ∈ (raw c a).source) :
    equation c (some a) y • normalized (lead (Radial.pivot a)) (c.direction y) =
      c.e (c.proj y) := by
  rw [coord_eq]
  exact congrArg Subtype.val
    (Tautological.expand (Radial.pivot a) (p := c.direction y) hy.2 ⟨_,c.mem_direction y⟩)

theorem radial_factor (h : f p = q) (hf : A.Immersion B f)
    {z : c.space} (hz : c.proj z = p)
    (a : Fin (n+1)) (b : Fin (m+1))
    (ha : z ∈ (raw c a).source) (hb : lift c d f z ∈ (raw d b).source) :
    ∃ u : c.space → ℂ, c.atlas.Good u z ∧ u z ≠ 0 ∧
      ∀ᶠ y in 𝓝 z, equation d (some b) (lift c d f y) = u y * equation c (some a) y := by
  have hzero : trans c d f 0 = 0 := by
    rw [trans,Function.comp_apply,Function.comp_apply,c.origin,h,d.zero]
  obtain ⟨L,hL,h0,he⟩ := matrix_factor (analytic c d f h (hf p).1) hzero
  let v := fun y => normalized (lead (Radial.pivot a)) (c.direction y)
  let u := fun y => lead (Radial.pivot b) (L (c.e (c.proj y)) (v y))
  have hu : c.e (c.proj z) = 0 := by rw [hz,c.zero]
  have hl : c.atlas.Good (fun w ↦ L (c.e (c.proj w))) z :=
    ((c.good (c.in_inner.mp ha.1)).comp (c.regular z)).postcomp
      (show AnalyticAt ℂ L (c.e (c.proj z)) by rwa [hu])
  have hv : c.atlas.Good v z := (good_normalized (basis n)
    (Radial.pivot a) (p := c.direction z) ha.2).comp (F := c.direction) (c.direction_regular ha.1)
  refine ⟨u,(hl.clm_apply hv).postcomp ((lead (Radial.pivot b)).analyticAt _),?_,?_⟩
  · let w : Fiber (d.direction (lift c d f z)) := ⟨L (c.e (c.proj z)) (v z),
      line_factor c d f h h0 he ha.1 (generator (Radial.pivot a) _).property⟩
    intro hn
    have hw := Tautological.expand (Radial.pivot b) (p := d.direction (lift c d f z)) hb.2 w
    change u z • _ = _ at hw
    rw [hn,zero_smul] at hw
    have hw' : L (c.e (c.proj z)) (v z) = 0 := congrArg Subtype.val hw.symm
    rw [hu,h0] at hw'
    exact ((map_ne_zero_iff _ (der_inj c d f h hf)).mpr (show v z ≠ 0 from
      normalized_ne_zero _ _ ha.2)) hw'
  filter_upwards [(raw c a).open_source.eventually_mem ha] with y hy
  have ht := he (c.e (c.proj y))
  rw [trans,Function.comp_apply,Function.comp_apply,c.e.left_inv (c.in_inner.mp hy.1)] at ht
  rw [coord_eq,proj_lift,← ht,mul_comm]
  have hw := congrArg (fun v => lead (Radial.pivot b) (L (c.e (c.proj y)) v))
    (radial_coordinate c a hy)
  rw [map_smul,map_smul,smul_eq_mul] at hw
  exact hw.symm

theorem local_factor (h : f p = q) (hf : A.Immersion B f) (ht : Topology.IsClosedEmbedding f)
    (z : c.space) : ∃ (a : Idx n) (b : Idx m) (u : c.space → ℂ),
    z ∈ U c a ∧ lift c d f z ∈ U d b ∧ c.atlas.Good u z ∧ u z ≠ 0 ∧
    ∀ᶠ y in 𝓝 z, equation d b (lift c d f y) = u y * equation c a y := by
  by_cases hz : c.proj z = p
  · obtain ⟨a,ha⟩ := raw_cover c z (hz.symm ▸ c.mem)
    have hs : d.proj (lift c d f z) ∈ d.e.source := by rw [proj_lift,hz,h]; exact d.mem
    obtain ⟨b,hb⟩ := raw_cover d _ hs
    obtain ⟨u,hg,hn,he⟩ := radial_factor c d f h hf hz a b ha hb
    exact ⟨some a,some b,u,ha,hb,hg,hn,he⟩
  refine ⟨none,none,fun _ => 1,hz,?_,good_const _,one_ne_zero,Eventually.of_forall fun _ => (one_mul _).symm⟩
  change d.proj (lift c d f z) ≠ q
  rw [proj_lift]
  exact fun e => hz (ht.injective (e.trans h.symm))

end
end KT3.CI.DP.Up

#print axioms KT3.CI.DP.Up.radial_factor
#print axioms KT3.CI.DP.Up.local_factor
