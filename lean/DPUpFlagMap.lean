import DPUpFlagClosed

/-! # §5. The strict transform as a closed embedding of the point blow-up -/
open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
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

namespace KT3.CI.DP.Up
noncomputable section
open AnalyticGeometry
attribute [local instance] OrderedCech.has_ext

variable {Y X : TopCat.{0}} [T2Space Y] [T2Space X]
    {A : Atlas Y} {B : Atlas X} {p : Y} {q : X} {n m : ℕ}
    (c : Center A p n) (d : Center B q m)
    {i : A.object ⟶ B.object} (hi : ClosedEmbedding.Presentation i)
    (h : i.val.base p = q)

def liftMap : c.atlas.object ⟶ d.atlas.object :=
  Atlas.morphism (lift_regular c d (show Y → X from i.val.base) h
    (Adjunction.immersion_of_stalks i (ClosedEmbedding.surjective hi)) hi.closed)

theorem liftMap_val (z : c.space) :
    (liftMap c d hi h).val.base z = lift c d (show Y → X from i.val.base) z := rfl

theorem liftMap_comp : liftMap c d hi h ≫ d.morphism = c.morphism ≫ i := by
  apply Functions.morphism_ext
  apply TopCat.ext
  intro z
  exact proj_lift c d (show Y → X from i.val.base) z

variable [CompactSpace Y]

theorem liftMap_closed : ClosedEmbedding.Presentation (liftMap c d hi h) := by
  have hf := Adjunction.immersion_of_stalks i (ClosedEmbedding.surjective hi)
  exact closed_immersion _ (lift_immersion c d _ h hf hi.closed) (lift_closed c d _ h hf hi.closed)

theorem liftMap_range :
    Set.range (show c.space → d.space from (liftMap c d hi h).val.base) =
      Strict.transform d (Set.range (show Y → X from i.val.base)) :=
  lift_range c d _ h (Adjunction.immersion_of_stalks i (ClosedEmbedding.surjective hi)) hi.closed

end
end KT3.CI.DP.Up

#print axioms KT3.CI.DP.Up.liftMap_comp
#print axioms KT3.CI.DP.Up.liftMap_closed
#print axioms KT3.CI.DP.Up.liftMap_range
