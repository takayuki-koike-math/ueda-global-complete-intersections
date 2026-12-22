import DPStrictIntersection
import ANNS.ChapterIII.ProperInclusion
import ANNS.ChapterIII.EmbeddingEquations

/-! # §2.2. Lifting the smooth curve across the exceptional fiber -/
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

variable {S : Set X}

def liftCurve (x : X) : c.space :=
  if x = p then c.exceptional (point e 0) else c.outer.symm x

theorem proj_lift (x : X) : c.proj (liftCurve c e x) = x := by
  unfold liftCurve
  split
  · next h => exact h.symm
  exact c.proj_outer x

theorem lift_point : liftCurve c e p = c.exceptional (point e 0) := by
  rw [liftCurve,ite_eq_left rfl]

theorem lift_chart {x : X} (hx : x ∈ c.e.source) (h : rest e (c.e x) = 0) :
    liftCurve c e x = c.inner.symm (param (basis r) e 0 (lead e (c.e x))) := by
  have hv : beta (basis r) (param (basis r) e 0 (lead e (c.e x))) = c.e x := by
    apply e.injective
    exact Prod.ext (param_lead (basis r) e 0 _)
      ((param_rest (basis r) e 0 _).trans ((smul_zero _).trans h.symm))
  by_cases hp : x = p
  · subst x
    rw [lift_point,c.zero,map_zero,param,zero_smul]
    exact (c.ofLocal_zero _).symm
  have he : c.proj (liftCurve c e x) ≠ p := by rwa [proj_lift]
  apply away_inj he
  change c.proj _ = c.proj _
  rw [proj_lift,c.proj_chart,hv,c.e.left_inv hx]

theorem lift_regular (hw : Adapted c e w)
    (hS : ∀ x ∈ c.e.source, x ∈ S ↔ w x = 0)
    (h : IsSubmanifold A S) :
    h.atlas.Regular c.atlas (fun x : S => liftCurve c e x.val) := by
  intro x
  by_cases hx : x.val = p
  · have hs : x.val ∈ c.e.source := hx.symm ▸ c.mem
    let t := fun y : S => lead e (c.e y.val)
    have ht : h.atlas.Good t x :=
      ((c.good hs).comp (h.inclusion x)).postcomp ((lead e).analyticAt _)
    have hg := param_regular (basis r) e (u := fun _ => 0) (good_const _) ht
    have ht' : param (basis r) e 0 (t x) ∈ c.inner.target := by
      change beta (basis r) _ ∈ c.e.target
      rw [param_beta,show t x = 0 by rw [show t x = lead e (c.e x.val) from rfl,hx,c.zero,map_zero],
        zero_smul]
      exact c.target
    apply ((c.inner_inv ht').comp (F := fun y => param (basis r) e 0 (t y)) hg).congr
    filter_upwards [(h.inclusion x).1.eventually
      (c.e.open_source.eventually_mem hs)] with y hy
    exact (lift_chart c e hy ((hw _ hy).trans ((hS _ hy).mp y.property))).symm
  apply ((c.lift_outside hx).comp (h.inclusion x)).congr
  filter_upwards [(h.inclusion x).1.eventually (isOpen_ne.mem_nhds hx)] with y hy
  exact (ite_eq_right hy).symm

theorem lift_range (hw : Adapted c e w)
    (hS : ∀ x ∈ c.e.source, x ∈ S ↔ w x = 0)
    (h : IsClosed S) :
    Set.range (fun x : S => liftCurve c e x.val) = transform c S := by
  ext y
  by_cases hp : c.proj y = p
  · rw [unique_above c e hw hS hp]
    constructor
    · rintro ⟨x,rfl⟩
      rw [proj_lift] at hp
      exact (congrArg (liftCurve c e) hp).trans (lift_point c e)
    intro he
    have h0 : p ∈ S := (hS _ c.mem).mpr (by rw [← hw _ c.mem,c.zero,map_zero])
    exact ⟨⟨p,h0⟩,(lift_point c e).trans he.symm⟩
  rw [off_iff c h hp]
  constructor
  · rintro ⟨x,rfl⟩
    rw [proj_lift]
    exact x.property
  intro hy
  exact ⟨⟨c.proj y,hy⟩,(away_inj hp (proj_lift c e (c.proj y)).symm).symm⟩

theorem lift_embedding (hw : Adapted c e w)
    (hS : ∀ x ∈ c.e.source, x ∈ S ↔ w x = 0)
    (h : IsSubmanifold A S) :
    h.atlas.Embedding c.atlas (fun x : S => liftCurve c e x.val) := by
  have hf := lift_regular c e hw hS h
  refine ⟨?_,Topology.IsEmbedding.of_comp hf.continuous c.regular.continuous ?_⟩
  · intro x
    apply (left_inverse_iff (hf x)).mpr
    obtain ⟨g,hg,he⟩ := (h.immersion x).retraction
    refine ⟨g ∘ c.proj,?_,?_⟩
    · have hr : A.RegularAt h.atlas g (c.proj (liftCurve c e x.val)) := by
        rw [proj_lift]
        exact hg
      exact hr.comp (c.regular _)
    filter_upwards [he] with y hy
    exact (congrArg g (proj_lift c e y.val)).trans hy
  rw [show c.proj ∘ (fun x : S => liftCurve c e x.val) = Subtype.val from
    funext fun x => proj_lift c e x.val]
  exact .subtypeVal

theorem smooth (hw : Adapted c e w)
    (hS : ∀ x ∈ c.e.source, x ∈ S ↔ w x = 0)
    (h : IsSubmanifold A S) :
    IsSubmanifold c.atlas (transform c S) := by
  apply definition_2_7.mpr
  refine ⟨transform_closed c S,?_⟩
  rw [← lift_range c e hw hS h.closed]
  exact (lift_embedding c e hw hS h).equations

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.proj_lift
#print axioms KT3.CI.DP.Strict.lift_point
#print axioms KT3.CI.DP.Strict.lift_chart
#print axioms KT3.CI.DP.Strict.lift_regular
#print axioms KT3.CI.DP.Strict.lift_range
#print axioms KT3.CI.DP.Strict.lift_embedding
#print axioms KT3.CI.DP.Strict.smooth
