import DPLiftCurve

/-! # §2.2. The radial parameter on the original source of the embedding -/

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

theorem liftMap_proj (y : Y) : c.proj ((liftMap c e hw hS).val.base y) = i.val.base y :=
  proj_lift c e _

theorem liftMap_axis : (liftMap c e hw hS).val.base q ∈ (patch c e).source := by
  rw [liftMap_val,lift_point]
  exact ⟨c.exceptional_inner _,point_mem e 0⟩

def liftParameter (y : Y) : H 1 :=
  fun _ => exceptionalEq c e ((liftMap c e hw hS).val.base y)

theorem liftParameter_immersion (hi : ClosedEmbedding.Presentation i) :
    A.ImmersionAt (plain 1) (liftParameter c e hw hS) q := by
  let S := Set.range (show Y → X from i.val.base)
  let j := liftMap c e hw hS
  have he : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  have hb : A.Embedding AX (show Y → X from i.val.base) :=
    ⟨ResidueStalks.immersion hi,he.toIsEmbedding⟩
  have h : IsSubmanifold AX S := definition_2_7.mpr ⟨he.isClosed_range,hb.equations⟩
  let g := smooth c e hw hS h
  have hy (y : Y) : j.val.base y ∈ transform c S := by
    rw [show transform c S = _ from (liftMap_range c e hw hS hi).symm]
    exact ⟨y,rfl⟩
  let f := fun y : Y => (⟨j.val.base y,hy y⟩ : transform c S)
  have hf : A.Regular g.atlas f := (g.regular_iff f).mpr (Atlas.regular_of_morphism j)
  obtain ⟨ht,ht',u,hu,hr,_,hl⟩ := simple c e hw hS g (f q) (liftMap_proj c e hw hS q)
  have hd : A.RegularAt (plain 1) (liftParameter c e hw hS) q :=
    regular_plain.mpr (ht'.comp (hf q))
  apply (left_inverse_iff hd).mpr
  have him : A.Immersion c.atlas (show Y → c.space from j.val.base) :=
    ResidueStalks.immersion (AX := c.atlas) (X := TopCat.of c.space) (liftMap_closed c e hw hS hi)
  obtain ⟨R,hR,hR'⟩ := (him q).retraction
  refine ⟨R ∘ Subtype.val ∘ u,?_,?_⟩
  · rw [show liftParameter c e hw hS q = 0 from ht]
    have hu' : c.atlas.RegularAt A R ((Subtype.val ∘ u) 0) := by
      rw [Function.comp_apply,hu]
      exact hR
    exact hu'.comp ((g.inclusion _).comp hr)
  filter_upwards [(hf q).1.eventually hl,hR'] with y hl' hR''
  exact (congrArg (R ∘ Subtype.val) hl').trans hR''

theorem liftParameter_surj (hi : ClosedEmbedding.Presentation i) (b : A.Pure 1) :
    Function.Surjective (fderiv ℂ (liftParameter c e hw hS ∘ (b.coord q).symm)
      (b.coord q q)) := by
  have hm := liftParameter_immersion c e hw hS hi
  let d := fderiv ℂ (liftParameter c e hw hS ∘ (b.coord q).symm) (b.coord q q)
  have hin : Function.Injective d := (immersionAt_iff hm.1 (b.admitted q)
    ((plain 1).admits_chart _) (b.mem q) ((plain 1).mem _)).mp hm
  exact (show Function.Injective d.toLinearMap ↔ Function.Surjective d.toLinearMap from
    LinearMap.injective_iff_surjective).mp hin

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.liftMap_proj
#print axioms KT3.CI.DP.Strict.liftMap_axis
#print axioms KT3.CI.DP.Strict.liftParameter_immersion
#print axioms KT3.CI.DP.Strict.liftParameter_surj
