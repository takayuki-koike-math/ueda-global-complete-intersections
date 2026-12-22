import DPLiftCurve

/-! # §2.2. A lift of the embedded curve over any center

The punctured curve is dense by its one-dimensional local chart.
This pins down the lift over the exceptional point independently of
the coordinates used to construct the blow-up. -/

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


theorem punctured_dense (b : A.Pure 1) (q : Y) : Dense {y | y ≠ q} := by
  intro y
  by_cases hy : y = q
  · subst y
    apply mem_closure_iff_frequently.mpr
    intro h
    let d := b.coord q
    have hq : q ∈ d.source := b.mem q
    have he : (id : H 1 → H 1) =ᶠ[𝓝 (d q)] Function.const _ (d q) := by
      filter_upwards [(d.tendsto_symm hq).eventually h,
        d.open_target.eventually_mem (d.map_source hq)] with z hz hz'
      have h' : d.symm z = q := not_not.mp hz
      exact (d.right_inv hz').symm.trans (congrArg d h')
    have hd := he.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_id,fderiv_const] at hd
    exact one_ne_zero (congrFun (DFunLike.congr_fun hd (1 : H 1)) 0)
  exact subset_closure hy

variable [T2Space X] (c : Center AX (i.val.base q) r)

theorem unique_lift (hi : ClosedEmbedding.Presentation i) (b : A.Pure 1)
    (j k : A.object ⟶ c.atlas.object)
    (hj : j ≫ c.morphism = i) (hk : k ≫ c.morphism = i) : j = k := by
  let : T2Space c.space := c.separated
  have hc := isClosed_eq (show Continuous (show Y → c.space from j.val.base) from
    j.val.base.hom.continuous) (show Continuous (show Y → c.space from k.val.base) from
    k.val.base.hom.continuous)
  have hd : {y | y ≠ q} ⊆ {y | j.val.base y = k.val.base y} := by
    intro y hy
    have he : c.proj (j.val.base y) = i.val.base y :=
      congrArg (fun t : A.object ⟶ AX.object => t.val.base y) hj
    have hf : c.proj (k.val.base y) = i.val.base y :=
      congrArg (fun t : A.object ⟶ AX.object => t.val.base y) hk
    exact away_inj (he.trans_ne (hi.closed.injective.ne hy)) (he.trans hf.symm)
  apply Functions.morphism_ext
  apply TopCat.ext
  intro y
  exact closure_minimal hd hc (punctured_dense b q y)

variable [CompactSpace Y]

theorem range_of_lift (hi : ClosedEmbedding.Presentation i) (b : A.Pure 1)
    (j : A.object ⟶ c.atlas.object) (hcomp : j ≫ c.morphism = i) :
    Set.range (show Y → c.space from j.val.base) =
      transform c (Set.range (show Y → X from i.val.base)) := by
  let : T2Space c.space := c.separated
  let F := (show Y → c.space from j.val.base)
  let S := Set.range (show Y → X from i.val.base)
  have hf : Continuous F := j.val.base.hom.continuous
  have he (y : Y) : c.proj (F y) = i.val.base y :=
    congrArg (fun t : A.object ⟶ AX.object => t.val.base y) hcomp
  have hd : {y | y ≠ q} ⊆ F ⁻¹' transform c S := by
    intro y hy
    exact subset_closure ⟨(he y).trans_ne (hi.closed.injective.ne hy),⟨y,(he y).symm⟩⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨y,rfl⟩
    exact closure_minimal hd ((transform_closed c S).preimage hf) (punctured_dense b q y)
  apply closure_minimal _ (isCompact_range hf).isClosed
  rintro z ⟨hz,y,hy⟩
  exact ⟨y,(away_inj hz ((he y).trans hy).symm).symm⟩

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.punctured_dense
#print axioms KT3.CI.DP.Strict.unique_lift
#print axioms KT3.CI.DP.Strict.range_of_lift
