import ANNS.ChapterIII.Centers
import ANNS.ChapterIII.OkaProperRange

/-!
# Lemma 4.3. The actual vanishing ideal of the embedded hypersurface

Identify the closed model of the image via its kernel on all open sets.
Compare the dimensions of the resulting analytic germs pointwise. This
also works when dimensions vary from one connected component to another.
-/
open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry
open AnalyticGeometry Codimension Dimension
open scoped Classical
namespace KT3.IdealSequence
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {R : LocRingSpC}

private theorem image_equations (i : B.object ⟶ R) (U : Opens R.space) (s : Sections R.space U) :
    i.val.c.app (op U) s = 0 ↔ s ∈ (vanishing R (Set.range i.val.base)).onOpen U := by
  rw [vanishing_iff]
  let V := (Opens.map i.val.base).obj U
  constructor
  · rintro h ⟨x,hx⟩ ⟨y,hy⟩
    change i.val.base y = x at hy
    subst x
    have e := LocRingSpC.remark_3_95 i (V := U) ⟨y,hx⟩ s
    rw [h,map_zero] at e
    exact e.symm
  · intro h
    apply Subtype.ext
    funext y
    have e := LocRingSpC.remark_3_95 i (V := U) y s
    exact (Atlas.value (A := B) (W := V) (i.val.c.app (op U) s) y).symm.trans
      (e.trans (h _ ⟨y.val,rfl⟩))

variable {i : B.object ⟶ A.object} (hi : ClosedEmbedding.Presentation i)

/-- The source is isomorphic to the reduced closed model of its image. -/
def imageIso : B.object ≅ (vanishing A.object (Set.range i.val.base)).object :=
  (vanishing A.object (Set.range i.val.base)).identify hi (image_equations i)

theorem imageIso_comp :
    (imageIso hi).hom ≫ (vanishing A.object (Set.range i.val.base)).inclusionMap = i :=
  (vanishing A.object (Set.range i.val.base)).identify_comp hi (image_equations i)

include hi in
theorem image_germ_dimension (y : Y) :
    ofGerm A.object (i.val.base y) (setGerm A.object (i.val.base y) (Set.range i.val.base)) =
      B.dim y := by
  let J := vanishing A.object (Set.range i.val.base)
  let p : J.base := (imageIso hi).hom.val.base y
  have hp : p.val = i.val.base y :=
    congrArg (fun g : B.object ⟶ A.object => g.val.base y) (imageIso_comp hi)
  have h : ofGerm A.object p.val (setGerm A.object p.val (Set.range i.val.base)) =
      B.dim y :=
    (closed_germ _ p).symm.trans ((iso_eq (imageIso hi) y).trans (smooth (B.modeledAt y)))
  rw [hp] at h
  exact h

variable [T2Space X] [SecondCountableTopology X]

include hi in
theorem image_hypersurface (hd : ∀ y : Y, A.dim (i.val.base y) = B.dim y + 1) :
    Hypersurface A.object (Set.range i.val.base) := by
  have he : Topology.IsEmbedding (show Y → X from i.val.base) := hi.closed.isEmbedding
  let : T2Space Y := he.t2Space
  let : SecondCountableTopology Y := he.secondCountableTopology
  refine ⟨A.manifold, analytic_proper_range i (example_2_31_i B.manifold)
    (example_2_31_i A.manifold) hi.closed.isProperMap, ?_⟩
  rintro x ⟨y,rfl⟩
  exact (atPoint_eq (smooth (A.modeledAt (i.val.base y))) (image_germ_dimension hi y)).trans
    ((congrArg (fun n => n - B.dim y) (hd y)).trans (Nat.add_sub_cancel_left _ _))

include hi in
theorem local_generator (hd : ∀ y : Y, A.dim (i.val.base y) = B.dim y + 1) (x : X) :
    ∃ U : Opens A.object.space, x ∈ U ∧ ∃ f : Sections A.object.space U,
      LocalEquation.Generates (vanishing A.object (Set.range i.val.base)) f ∧
      LocalEquation.Regular A.object f ∧
      (∀ p : U, p.val ∈ Set.range i.val.base ↔ A.object.value p f = 0) ∧
      (x ∉ Set.range i.val.base → f = 1) := by
  obtain ⟨U,hu,f,hf,hr,_,hz,_,h1⟩ :=
    LocalEquation.proposition_2_60 (image_hypersurface hi hd) x
  exact ⟨U,hu,f,hf,hr,hz,h1⟩

include hi in
theorem rank_of_local_dimension (hd : ∀ y : Y, A.dim (i.val.base y) = B.dim y + 1) :
    Modules.Rank (vanishing A.object (Set.range i.val.base)).asModule 1 :=
  Resolution.invertible_hypersurface (image_hypersurface hi hd)

include hi in
theorem rank_one {d : ℕ} (hX : A.Pure (d+1)) (hY : B.Pure d) :
    Modules.Rank (vanishing A.object (Set.range i.val.base)).asModule 1 :=
  rank_of_local_dimension hi fun y => (hX _).trans (congrArg Nat.succ (hY y).symm)

end
end KT3.IdealSequence
#print axioms KT3.IdealSequence.imageIso
#print axioms KT3.IdealSequence.image_germ_dimension
#print axioms KT3.IdealSequence.image_hypersurface
#print axioms KT3.IdealSequence.local_generator
#print axioms KT3.IdealSequence.rank_of_local_dimension
#print axioms KT3.IdealSequence.rank_one
