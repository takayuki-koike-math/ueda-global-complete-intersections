import DPStrictChart

/-! # §2.1. The residual equations cut out the strict transforms

Take the topological closure of the inverse image away from the center.
The calculation works both for an individual equation and for their tuple. -/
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

def transform (S : Set X) : Set c.space :=
  closure {y | c.proj y ≠ p ∧ c.proj y ∈ S}

theorem coordinates (z : c.space) :
    patch c f z = (Slice.blocks r 1).symm
      (ratios f (c.direction z),fun _ => exceptionalEq c f z) := by
  unfold exceptionalEq
  rw [← c.chart_proj]
  rfl

theorem residual_coord (z : c.space) :
    equations c f f z = Slice.first r 1 (patch c f z) := by
  rw [coordinates]
  exact (congrArg Prod.fst ((Slice.blocks r 1).apply_symm_apply
    (ratios f (c.direction z),fun _ => exceptionalEq c f z))).symm

theorem exceptional_coord (z : c.space) :
    exceptionalEq c f z = Slice.last r 1 (patch c f z) 0 := by
  rw [coordinates]
  exact congrArg (fun y => y.2 0) ((Slice.blocks r 1).apply_symm_apply
    (ratios f (c.direction z),fun _ => exceptionalEq c f z)).symm

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (Q : H r →L[ℂ] E)

theorem punctured_iff (hw : Adapted c e w) (hz : z ∈ (patch c f).source)
    (hne : c.proj z ≠ p) :
    Q (w (c.proj z)) = 0 ↔ Q (equations c e f z) = 0 := by
  have ht : exceptionalEq c f z ≠ 0 := mt (exceptional_iff c f hz).mp hne
  rw [pull_equations c e f hw hz,map_smul,smul_eq_zero,or_iff_right ht]

theorem transform_iff (hw : Adapted c e w) (hz : z ∈ (patch c f).source) :
    z ∈ transform c {x | Q (w x) = 0} ↔ Q (equations c e f z) = 0 := by
  let a := patch c f
  constructor
  · intro h
    by_contra hn
    have hc := Q.continuous.continuousAt.comp (good_equations c e f hz).continuousAt
    apply (mem_closure_iff_frequently.mp h)
    filter_upwards [a.open_source.eventually_mem hz,hc.eventually (isOpen_ne.mem_nhds hn)]
      with y hy hn'
    exact fun h' => hn' ((punctured_iff c e f Q hw hy h'.1).mp h'.2)
  intro h
  by_cases hne : c.proj z ≠ p
  · exact subset_closure ⟨hne,(punctured_iff c e f Q hw hz hne).mpr h⟩
  have he := (exceptional_iff c f hz).mpr (not_not.mp hne)
  let u := ratios f (c.direction z)
  let path := fun t : ℂ => (Slice.blocks r 1).symm (u,fun _ => t)
  have h0 : path 0 = a z := by
    rw [show a z = _ from coordinates c f z,he]
  have hc : Continuous path :=
    (Slice.blocks r 1).symm.continuous.comp
      (continuous_const.prodMk (continuous_pi fun _ => continuous_id))
  have ht : Tendsto path (𝓝[≠] 0) (𝓝 (a z)) := by
    rw [← h0]
    exact (hc.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  apply mem_closure_iff_frequently.mpr
  intro hn
  have nh := ((a.tendsto_symm hz).comp ht).eventually hn
  obtain ⟨t,ht',hy,hn'⟩ := (show ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 ∧ path t ∈ a.target ∧
      a.symm (path t) ∉ {y | c.proj y ≠ p ∧ c.proj y ∈ {x | Q (w x) = 0}} from
    (show ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ 0 from self_mem_nhdsWithin).and ((ht.eventually (a.open_target.eventually_mem (a.map_source hz))).and nh)).exists
  let y := a.symm (path t)
  have hy' : y ∈ a.source := a.map_target hy
  have hb : Slice.blocks r 1 (patch c f y) = (u,fun _ => t) := by
    rw [show patch c f y = path t from a.right_inv hy]
    exact (Slice.blocks r 1).apply_symm_apply _
  have hp : c.proj y ≠ p := by
    intro hp
    apply ht'
    exact (congrArg (fun v => v.2 0) hb).symm.trans
      ((exceptional_coord c f y).symm.trans ((exceptional_iff c f hy').mpr hp))
  have hd : c.direction y = c.direction z := by
    have ha : ratios f (c.direction y) = ratios f (c.direction z) :=
      (residual_coord c f y).trans (congrArg Prod.fst hb)
    exact (point_ratios f hy'.2).symm.trans
      ((congrArg (point f) ha).trans (point_ratios f hz.2))
  apply hn'
  refine ⟨hp,(punctured_iff c e f Q hw hy' hp).mpr ?_⟩
  unfold equations
  rw [hd]
  exact h

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.coordinates
#print axioms KT3.CI.DP.Strict.residual_coord
#print axioms KT3.CI.DP.Strict.exceptional_coord
#print axioms KT3.CI.DP.Strict.punctured_iff
#print axioms KT3.CI.DP.Strict.transform_iff
