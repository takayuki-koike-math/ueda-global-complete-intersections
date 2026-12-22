import DPStrictOrder

/-! # §2.1. The curve as a closed embedding in the blow-up

Use the original source of the closed embedding and its original
holomorphic structure. The lifted morphism has the strict transform as
its range and its composite with blowdown is the given morphism. -/
open TopologicalSpace Filter Set CategoryTheory
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Strict
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {q : Y} {r : ℕ}
    [T1Space X]
    (c : Center AX (i.val.base q) r)
    (e : ProjectiveAtlas.Frame (H (r+1)) r)
    {w : X → H r} (hw : Adapted c e w)
    (hS : ∀ x ∈ c.e.source,
      x ∈ Set.range (show Y → X from i.val.base) ↔ w x = 0)

include hw hS in
theorem liftMap_regular :
    A.Regular c.atlas (fun y : Y => liftCurve c e (i.val.base y)) := by
  intro x
  by_cases hx : (i.val.base x) = i.val.base q
  · have hs : (i.val.base x) ∈ c.e.source := hx.symm ▸ c.mem
    let t := fun y : Y => lead e (c.e (i.val.base y))
    have ht : A.Good t x :=
      ((c.good hs).comp (Atlas.regular_of_morphism i x)).postcomp ((lead e).analyticAt _)
    have hg := param_regular (basis r) e (u := fun _ => 0) (good_const _) ht
    have ht' : param (basis r) e 0 (t x) ∈ c.inner.target := by
      change beta (basis r) _ ∈ c.e.target
      rw [param_beta,show t x = 0 by rw [show t x = lead e (c.e (i.val.base x)) from rfl,hx,c.zero,map_zero],
        zero_smul]
      exact c.target
    apply ((c.inner_inv ht').comp (F := fun y => param (basis r) e 0 (t y)) hg).congr
    filter_upwards [(Atlas.regular_of_morphism i x).1.eventually
      (c.e.open_source.eventually_mem hs)] with y hy
    exact (lift_chart c e hy ((hw _ hy).trans ((hS _ hy).mp ⟨y,rfl⟩))).symm
  apply ((c.lift_outside hx).comp (Atlas.regular_of_morphism i x)).congr
  filter_upwards [(Atlas.regular_of_morphism i x).1.eventually (isOpen_ne.mem_nhds hx)] with y hy
  exact (ite_eq_right hy).symm


def liftMap : A.object ⟶ c.atlas.object :=
  Atlas.morphism (liftMap_regular c e hw hS)

theorem liftMap_val (y : Y) :
    (liftMap c e hw hS).val.base y = liftCurve c e (i.val.base y) := rfl

theorem liftMap_comp : liftMap c e hw hS ≫ c.morphism = i := by
  apply Functions.morphism_ext
  apply TopCat.ext
  intro y
  exact proj_lift c e (i.val.base y)

theorem liftMap_range (hi : ClosedEmbedding.Presentation i) :
    Set.range (show Y → c.space from (liftMap c e hw hS).val.base) =
      transform c (Set.range (show Y → X from i.val.base)) := by
  have he : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  rw [← lift_range c e hw hS he.isClosed_range]
  ext z
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨⟨i.val.base y,⟨y,rfl⟩⟩,rfl⟩
  rintro ⟨⟨x,y,rfl⟩,rfl⟩
  exact ⟨y,rfl⟩

theorem liftMap_closed (hi : ClosedEmbedding.Presentation i) :
    ClosedEmbedding.Presentation (liftMap c e hw hS) := by
  let j := liftMap c e hw hS
  apply AnalyticGeometry.ClosedCriterion.presentation
  · have he : Topology.IsEmbedding (c.proj ∘ (show Y → c.space from j.val.base)) := by
      rw [show c.proj ∘ (show Y → c.space from j.val.base) =
          (show Y → X from i.val.base) from funext fun y => proj_lift c e (i.val.base y)]
      exact hi.closed.toIsEmbedding
    refine ⟨Topology.IsEmbedding.of_comp j.val.base.hom.continuous c.regular.continuous he,?_⟩
    change IsClosed (Set.range (show Y → c.space from (liftMap c e hw hS).val.base))
    rw [liftMap_range c e hw hS hi]
    exact transform_closed c _
  · intro y
    have hs := ClosedEmbedding.surjective hi y
    rw [← liftMap_comp c e hw hS] at hs
    let u : A.object.space.toPresheafedSpace ⟶ c.atlas.object.space.toPresheafedSpace :=
      j.val.toHom
    change Function.Surjective ((u ≫ c.morphism.val.toHom).stalkMap y) at hs
    rw [AlgebraicGeometry.PresheafedSpace.stalkMap.comp] at hs
    intro f
    obtain ⟨g,hg⟩ := hs f
    exact ⟨c.morphism.val.stalkMap (j.val.base y) g,hg⟩

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.liftMap_regular
#print axioms KT3.CI.DP.Strict.liftMap
#print axioms KT3.CI.DP.Strict.liftMap_val
#print axioms KT3.CI.DP.Strict.liftMap_comp
#print axioms KT3.CI.DP.Strict.liftMap_range
#print axioms KT3.CI.DP.Strict.liftMap_closed
