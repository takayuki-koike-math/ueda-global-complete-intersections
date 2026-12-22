import ANNS.ChapterIII.SequenceOver
import DPPointBlowup
import ANNS.ChapterIII.BlowupHypersurface

/-! # Example 2.1. Distinct point blow-ups over the projective plane

Each center is taken outside the fibers of the earlier points. The
atlas at each step is the point blow-up of ANNS III.2.15. -/
open CategoryTheory TopologicalSpace Filter Set
open scoped Topology Classical ContDiff
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open HolBundle AnalyticGeometry PointBlowup
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7300
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 175000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Surface
noncomputable section

open Modification

abbrev plane := ProjectiveAtlas.standard 2
abbrev Plane := plane.object.space

/-- The set records the images in the original plane, excluding infinitely
near points. An isomorphism permits a change of model of the plane. -/
inductive AtPoints : {X : Type} → [_t : TopologicalSpace X] → (A : Atlas X) →
    (A.object ⟶ plane.object) → Set Plane → Prop
  | start {X : Type} [TopologicalSpace X] {A : Atlas X}
      {π : A.object ⟶ plane.object} (e : Over π ∅) : AtPoints A π ∅
  | step {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      {A : Atlas X} {π : A.object ⟶ plane.object} {Z : Set Plane}
      (h : AtPoints A π Z) {q : X} (d : Center A q 1) (hq : π.val.base q ∉ Z) :
      AtPoints d.atlas (d.morphism ≫ π) (insert (π.val.base q) Z)

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {π : A.object ⟶ plane.object} {Z : Set Plane}

theorem AtPoints.finite (h : AtPoints A π Z) : Z.Finite := by
  induction h with
  | start _ => exact finite_empty
  | step _ _ _ ih => exact ih.insert _

theorem AtPoints.over (h : AtPoints A π Z) : Over π Z := by
  induction h with
  | start e => exact e
  | @step X _ _ _ A π Z h q d _ ih =>
    have g := (point_over d).comp_finite ih (finite_singleton q)
    rwa [image_singleton,union_comm,singleton_union] at g

theorem AtPoints.steps (h : AtPoints A π Z) : Resolution.Steps π Z Z.ncard := by
  induction h with
  | start e => rw [ncard_empty]; exact .iso e
  | @step X _ _ _ A π Z h q d hq ih =>
    rw [ncard_insert_of_notMem hq h.finite]
    exact (ih.enlarge (subset_insert _ _)).comp
      (.chart d (show π.val.base q ∈ insert (π.val.base q) Z from mem_insert _ _))

/-- Each exceptional fiber is a projective line, including the old
exceptional curves after a further blow-up at a different point. -/
theorem AtPoints.exceptional (h : AtPoints A π Z) (p : Plane) (hp : p ∈ Z) :
    ∃ e : Direction 1 → X, (ProjectiveAtlas.standard 1).Immersion A e ∧
      Function.Injective e ∧ ∀ x : X, π.val.base x = p ↔ x ∈ Set.range e := by
  induction h with
  | start _ => exact False.elim hp
  | @step X _ _ _ A π Z h q d hq ih =>
    rcases hp with rfl | hp
    · refine ⟨d.exceptional,?_,above_inj,?_⟩
      · intro l
        refine (Atlas.left_inverse_iff (d.hol_exceptional l)).mpr ?_
        exact ⟨Tautological.line (basis 1) ∘ d.inner,
          (Tautological.projection (basis 1) _).comp (d.inner_hol (d.exceptional_inner l)),
          Eventually.of_forall (fun _ => rfl)⟩
      · intro x
        rw [← d.over_center]
        change π.val.base (d.proj x) = π.val.base q ↔ d.proj x = q
        exact ⟨fun he => (h.over.away.injective hq he.symm).symm,
          fun he => congrArg π.val.base he⟩
    obtain ⟨e,hi,hinj,hr⟩ := ih hp
    have he (l) : π.val.base (e l) = p := (hr _).mpr (mem_range_self l)
    have hn (l) : e l ≠ q := by
      intro hl
      exact hq ((congrArg π.val.base hl.symm).trans (he l) ▸ hp)
    refine ⟨d.outer.symm ∘ e,?_,?_,?_⟩
    · intro l
      have hu : A.ImmersionAt d.atlas d.outer.symm (e l) :=
        (Atlas.left_inverse_iff (d.lift_outside (hn l))).mpr
          ⟨d.proj,d.regular _,Eventually.of_forall (fun y => d.proj_outer y)⟩
      exact hu.comp (hi l)
    · intro u v huv
      apply hinj
      exact (d.proj_outer (e u)).symm.trans ((congrArg d.proj huv).trans (d.proj_outer (e v)))
    · intro x
      change π.val.base (d.proj x) = p ↔ _
      constructor
      · intro hx
        obtain ⟨l,hl⟩ := (hr _).mp hx
        exact ⟨l,(congrArg d.outer.symm hl).trans
          (d.outer.left_inv (d.in_outer.mpr (hl ▸ hn l)))⟩
      · rintro ⟨l,rfl⟩
        rw [Function.comp_apply,d.proj_outer]
        exact he l


/-- The exceptional curves indexed by their images in the plane. -/
def Exceptional (A : Atlas X) (π : A.object ⟶ plane.object) (Z : Set Plane)
    (e : Z → Direction 1 → X) : Prop :=
  ∀ p, (ProjectiveAtlas.standard 1).ProperEmbedding A (e p) ∧
    ∀ x : X, π.val.base x = p.val ↔ x ∈ Set.range (e p)

theorem AtPoints.curves [T2Space X] (h : AtPoints A π Z) :
    ∃ e : Z → Direction 1 → X, Exceptional A π Z e := by
  choose e hi hinj hr using (fun p : Z => h.exceptional p.val p.property)
  refine ⟨e,fun p => ⟨?_,hr p⟩⟩
  let _ : CompactSpace (Direction 1) := (ProjectiveAtlas.standard_manifold 1).2.2
  have hc := (hi p).regular.continuous
  exact ⟨⟨hi p,(hc.isClosedEmbedding (hinj p)).isEmbedding⟩,hc.isProperMap⟩

theorem Exceptional.off {e : Z → Direction 1 → X} (h : Exceptional A π Z e) (q : X) :
    (∀ p, q ∉ range (e p)) ↔ π.val.base q ∉ Z := by
  constructor
  · intro hq hz
    exact hq ⟨_,hz⟩ (((h _).2 q).mp rfl)
  · intro hq p hp
    exact hq (((h p).2 q).mpr hp ▸ p.property)

variable [T2Space X] [SecondCountableTopology X]

/-- After the ninth blow-up, the composite over the same projective plane
has exactly the nine displayed exceptional fibers and is an isomorphism
away from them. -/
theorem ninth (h : AtPoints A π Z) (hc : Z.ncard = 8)
    {e : Z → Direction 1 → X} (he : Exceptional A π Z e)
    (q : X) (hq : ∀ p, q ∉ range (e p)) (d : Center A q 1) :
    let Z' := insert (π.val.base q) Z
    let ρ := d.morphism ≫ π
    π.val.base q ∉ Z ∧ Z'.ncard = 9 ∧ AtPoints d.atlas ρ Z' ∧
    Resolution.Steps ρ Z' 9 ∧ Over ρ Z' ∧
    ∃ f : Z' → Direction 1 → d.space, Exceptional d.atlas ρ Z' f := by
  intro Z' ρ
  have hn := (he.off q).mp hq
  have hnine : Z'.ncard = 9 := by
    dsimp only [Z']
    rw [ncard_insert_of_notMem hn h.finite,hc]
  have h' := h.step d hn
  let _ := d.separated
  exact ⟨hn,hnine,h',hnine ▸ h'.steps,h'.over,h'.curves⟩

end
end KT3.CI.DP.Surface
#print axioms KT3.CI.DP.Surface.AtPoints.finite
#print axioms KT3.CI.DP.Surface.AtPoints.over
#print axioms KT3.CI.DP.Surface.AtPoints.steps
#print axioms KT3.CI.DP.Surface.AtPoints.exceptional
#print axioms KT3.CI.DP.Surface.AtPoints.curves
#print axioms KT3.CI.DP.Surface.Exceptional.off
#print axioms KT3.CI.DP.Surface.ninth
