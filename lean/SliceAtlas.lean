import AmbientIdealCoordinates
import ANNS.ChapterIII.SubmanifoldMaps
import ANNS.ChapterIII.VanishingSubspace
import ANNS.ChapterIII.ClosedStalkCriterion

/-! # Closed regular level sets and factorization through the induced atlas

The equations need only be defined as germs and may vary with the point.
The factorization of a closed embedding remains a closed embedding on
the level of locally ringed spaces, by surjectivity on stalks.
-/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Classical Topology
noncomputable section
namespace KT3.CI
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {AX : Atlas X} {A : Atlas Y} {S : Set X} {N n r : ℕ}

theorem slice_frame_exists (bx : AX.Pure N) (hd : N = n+r)
    (p : S) (w : X → H r) (hw : AX.Good w p.val)
    (hl : ∀ᶠ y in 𝓝 p.val, y ∈ S ↔ w y = 0)
    (he : Function.Surjective (fderiv ℂ (w ∘ (bx.coord p.val).symm)
      (bx.coord p.val p.val))) :
    ∃ a : Slice.Frame AX p n r, ∀ y ∈ a.e.source, Slice.last n r (a.e y) = w y := by
  subst N
  obtain ⟨e,ha,hp,hs,hz,he'⟩ := LocalChoice.vector_chart bx
    (U := {y | y ∈ S ↔ w y = 0}) hl hw (hl.self_of_nhds.mp p.property) he
  have loc : ∀ y ∈ e.source, y ∈ S ↔ Slice.last n r (e y) = 0 := by
    intro y hy
    rw [he' y hy]
    exact hs hy
  exact ⟨⟨e,ha,hp,hz,loc⟩,he'⟩

theorem slice_submanifold (bx : AX.Pure N) (hd : N = n+r) (hc : IsClosed S)
    (he : ∀ p : S, ∃ w : X → H r, AX.Good w p.val ∧
      (∀ᶠ y in 𝓝 p.val, y ∈ S ↔ w y = 0) ∧
      Function.Surjective (fderiv ℂ (w ∘ (bx.coord p.val).symm) (bx.coord p.val p.val))) :
    ∃ h : IsSubmanifold AX S, h.atlas.Pure n := by
  have hfr : ∀ p : S, Nonempty (Slice.Frame AX p n r) := by
    intro p
    obtain ⟨w,hw,hl,hs⟩ := he p
    exact ⟨(slice_frame_exists bx hd p w hw hl hs).choose⟩
  let h : IsSubmanifold AX S := ⟨hc,fun p => ⟨n,r,hfr p⟩⟩
  exact ⟨h,h.pure_iff.mpr (fun p => ⟨r,hfr p⟩)⟩

variable (h : IsSubmanifold AX S) (i : A.object ⟶ AX.object)
    (hi : ∀ y : Y, i.val.base y ∈ S)

def sliceLift : A.object ⟶ h.atlas.object :=
  Atlas.morphism ((h.regular_iff (B := A) (fun y => ⟨i.val.base y,hi y⟩)).mpr
    (Atlas.regular_of_morphism i))

theorem sliceLift_val (y : Y) :
    (sliceLift h i hi).val.base y = (⟨i.val.base y,hi y⟩ : S) := rfl

theorem sliceLift_comp : sliceLift h i hi ≫ h.inclusionMap = i :=
  Functions.morphism_ext rfl

theorem sliceLift_unique (j : A.object ⟶ h.atlas.object) (e : j ≫ h.inclusionMap = i) :
    j = sliceLift h i hi := by
  apply Functions.morphism_ext
  apply TopCat.ext
  intro y
  apply Subtype.ext
  exact congrArg (fun k : A.object ⟶ AX.object => k.val.base y) e

theorem sliceLift_presentation (hp : ClosedEmbedding.Presentation i) :
    ClosedEmbedding.Presentation (sliceLift h i hi) := by
  let j := sliceLift h i hi
  apply AnalyticGeometry.ClosedCriterion.presentation
  · refine ⟨⟨Topology.IsInducing.of_comp j.val.base.hom.continuous
        continuous_subtypeVal hp.closed.isInducing,?_⟩,?_⟩
    · intro y z hy
      exact hp.closed.injective (congrArg Subtype.val hy)
    · have e : range j.val.base = (Subtype.val : S → X) ⁻¹' range i.val.base := by
        ext z
        constructor
        · rintro ⟨y,rfl⟩
          exact ⟨y,rfl⟩
        · rintro ⟨y,hy⟩
          exact ⟨y,Subtype.ext hy⟩
      rw [e]
      exact hp.closed.isClosed_range.preimage continuous_subtypeVal
  · intro y
    have hs := ClosedEmbedding.surjective hp y
    rw [← sliceLift_comp h i hi] at hs
    let w : A.object.space.toPresheafedSpace ⟶ h.atlas.object.space.toPresheafedSpace :=
      j.val.toHom
    change Function.Surjective ((w ≫ h.inclusionMap.val.toHom).stalkMap y) at hs
    rw [AlgebraicGeometry.PresheafedSpace.stalkMap.comp] at hs
    intro f
    obtain ⟨g,hg⟩ := hs f
    exact ⟨h.inclusionMap.val.stalkMap (j.val.base y) g,hg⟩

end KT3.CI
end

#print axioms KT3.CI.slice_frame_exists
#print axioms KT3.CI.slice_submanifold
#print axioms KT3.CI.sliceLift_comp
#print axioms KT3.CI.sliceLift_unique
#print axioms KT3.CI.sliceLift_presentation
