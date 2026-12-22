import DPLiftCurveRadial

/-! # §2.2. Existence of the embedded strict transform for an arbitrary point blow-up -/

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

open HolBundle AnalyticGeometry CurveIndex Cartier Cartier.Twist Principal Blow

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {q : Y} {r : ℕ}
    [T2Space X] (c : Center AX (i.val.base q) r)

variable [CompactSpace Y]

theorem closed_of_lift (hi : ClosedEmbedding.Presentation i) (b : A.Pure 1)
    (j : A.object ⟶ c.atlas.object) (hj : j ≫ c.morphism = i) :
    ClosedEmbedding.Presentation j := by
  apply AnalyticGeometry.ClosedCriterion.presentation
  · have he : Topology.IsEmbedding (c.proj ∘ (show Y → c.space from j.val.base)) := by
      rw [show c.proj ∘ (show Y → c.space from j.val.base) =
          (show Y → X from i.val.base) from
        funext fun y => congrArg (fun t : A.object ⟶ AX.object => t.val.base y) hj]
      exact hi.closed.toIsEmbedding
    refine ⟨Topology.IsEmbedding.of_comp j.val.base.hom.continuous c.regular.continuous he,?_⟩
    change IsClosed (Set.range (show Y → c.space from j.val.base))
    rw [range_of_lift c hi b j hj]
    exact transform_closed c _
  · intro y
    have hs := ClosedEmbedding.surjective hi y
    rw [← hj] at hs
    let u : A.object.space.toPresheafedSpace ⟶ c.atlas.object.space.toPresheafedSpace :=
      j.val.toHom
    change Function.Surjective ((u ≫ c.morphism.val.toHom).stalkMap y) at hs
    rw [AlgebraicGeometry.PresheafedSpace.stalkMap.comp] at hs
    intro f
    obtain ⟨g,hg⟩ := hs f
    exact ⟨c.morphism.val.stalkMap (j.val.base y) g,hg⟩

variable [T2Space Y] [SecondCountableTopology Y]

theorem lift_exists (hi : ClosedEmbedding.Presentation i) (b : A.Pure 1)
    (bx : AX.Pure (1+r)) (F : HolBundle.Object AX 1)
    {s : Fin r → Descent.Frame.sec F.sheaf ⊤} (tr : IsTransverse i bx s)
    (hz : NoOtherZeros i s) :
    ∃ j : A.object ⟶ c.atlas.object,
      ClosedEmbedding.Presentation j ∧ j ≫ c.morphism = i ∧
      Intersection.restrictLine j (Line.cl (Blow.corrected c F)) =
        Intersection.restrictLine i (Line.cl F) -
          pic (pointDivisor A.manifold (A.pure_iff.mpr b) q) := by
  obtain ⟨U,a,d,e,hU,hw⟩ := section_center bx tr q
  have hS (x : X) (hx : x ∈ d.e.source) :
      x ∈ Set.range (show Y → X from i.val.base) ↔ components s a x = 0 := by
    rw [← zero_image bx F.rank tr hz]
    exact shared d (D := zeroSet s) (fun _ hy => zero_iff s a (hU hy)) x hx
  let j := liftMap d e hw hS ≫ (d.compare c).toIso.hom
  have hj : j ≫ c.morphism = i := by
    unfold j
    rw [Category.assoc,d.over_ringed,liftMap_comp]
  exact ⟨j,closed_of_lift c hi b j hj,hj,restricted_of_lift c hi b F j hj⟩

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.closed_of_lift
#print axioms KT3.CI.DP.Strict.lift_exists
