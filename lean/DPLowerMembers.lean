import DPDown
import DPStrict
import DPLowerRestriction

/-! # §2.2. Partial intersections of one tuple of members of the polarization

The members are numbered in reverse order, so the k-th level has
dimension k+1 and level zero is the common zero locus of all members.
-/
open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle AnalyticGeometry.Cartier.Pullback
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down
noncomputable section

open AnalyticGeometry

variable {T : Stage} {r d : ℕ} (s : Fin (r+1) → sec T.L.sheaf ⊤)

def partialZero (k : ℕ) : Set T.X :=
  {x | ∀ j : Fin (r+1), k ≤ j.val → x ∈ Strict.zeroSet s j}

theorem partial_top : partialZero s (r+1) = Set.univ := by
  ext x
  exact iff_of_true (fun j hj => False.elim (Nat.not_le_of_lt j.isLt hj)) trivial

theorem partial_next (j : Fin (r+1)) (x : T.X) :
    x ∈ partialZero s j.val ↔ x ∈ partialZero s (j.val+1) ∧ x ∈ Strict.zeroSet s j := by
  refine ⟨fun h => ⟨fun a ha => h a (Nat.le_of_succ_le ha),h j le_rfl⟩,?_⟩
  rintro ⟨h,g⟩ a ha
  rcases ha.eq_or_lt with he|hl
  · exact (Fin.ext he : j = a) ▸ g
  · exact h a hl

structure Selected : Prop where
  smooth : ∀ k : Fin (r+1), IsSubmanifold T.A (partialZero s k.val)
  dimension : ∀ k, (smooth k).atlas.Pure (k.val+1)
  connected : ∀ k : Fin (r+1), ConnectedSpace (partialZero s k.val)

/-- A level with its natural map to the original manifold. -/
structure Member (T : Stage) (S : Set T.X) (d : ℕ) where
  V : Stage
  b : V.A.Pure d
  incl : V.A.object ⟶ T.A.object
  closed : ClosedEmbedding.Presentation incl
  image_eq : Set.range (show V.X → T.X from incl.val.base) = S
  line : Intersection.restrictLine incl (Line.cl T.L) = Line.cl V.L
  t2 : T2Space V.X
  countable : SecondCountableTopology V.X
  compact : CompactSpace V.X
  connected : ConnectedSpace V.X
  factor : ∀ {Y : TopCat.{0}} {A : Atlas Y} (f : A.object ⟶ T.A.object),
    ClosedEmbedding.Presentation f → (∀ y : Y, f.val.base y ∈ S) →
    ∃ g : A.object ⟶ V.A.object, ClosedEmbedding.Presentation g ∧ g ≫ incl = f

variable {S : Set T.X} [T2Space T.X] [CompactSpace T.X] [SecondCountableTopology T.X]

def Member.sub (h : IsSubmanifold T.A S) (b : h.atlas.Pure d) (hc : ConnectedSpace S) :
    Member T S d where
  V := ⟨TopCat.of S,h.atlas,T.L.data.pullObject h.inclusion⟩
  b := b
  incl := h.inclusionMap
  closed := h.presentation
  image_eq := Subtype.range_coe
  line := Adjunction.pull_class T.L h.inclusion
  t2 := inferInstanceAs (T2Space S)
  countable := inferInstanceAs (SecondCountableTopology S)
  compact := isCompact_iff_compactSpace.mp h.closed.isCompact
  connected := hc
  factor := fun f hf hy =>
    ⟨sliceLift h f hy,sliceLift_presentation h f hy hf,sliceLift_comp h f hy⟩

variable [ConnectedSpace T.X]

def Member.ambient (h : S = Set.univ) (b : T.A.Pure d) : Member T S d where
  V := T
  b := b
  incl := 𝟙 _
  closed := by
    let G : Flag 0 := Flag.ofCuts (fun _ => T) (fun _ h => False.elim (Nat.not_lt_zero _ h))
    exact G.inclusion_closed 0 le_rfl
  image_eq := (Set.range_id (α := T.X)).trans h.symm
  line := Intersection.restrict_id _
  t2 := inferInstance
  countable := inferInstance
  compact := inferInstance
  connected := inferInstance
  factor := fun f hf _ => ⟨f,hf,Category.comp_id _⟩

variable {s} (P : Selected s) (b : T.A.Pure (r+2))

def Selected.row (k : Fin (r+2)) : Member T (partialZero s k.val) (k.val+1) :=
  if h : k.val < r+1 then
    Member.sub (P.smooth ⟨k.val,h⟩) (P.dimension ⟨k.val,h⟩) (P.connected ⟨k.val,h⟩)
  else
    Member.ambient (by rw [show k.val = r+1 by omega,partial_top])
      (by rw [show k.val = r+1 by omega]; exact b)

inductive TopId (T : Stage) : (Z : Stage) → (Z.A.object ⟶ T.A.object) → Prop
  | actual : TopId T T (𝟙 _)

theorem Selected.top_id :
    TopId T (P.row b (Fin.last (r+1))).V (P.row b (Fin.last (r+1))).incl := by
  unfold Selected.row
  rw [dite_eq_right (show ¬ (Fin.last (r+1)).val < r+1 from Nat.lt_irrefl _)]
  exact .actual

end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.partial_top
#print axioms KT3.CI.DP.Down.partial_next
#print axioms KT3.CI.DP.Down.Selected.top_id
