import LinearFrameSelect
import LinearFramePhase

/-! # Normalized equations from a flat neighborhood in all codimensions -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open Descent Descent.Frame AnalyticGeometry
open scoped Topology Classical
namespace KT3.CI
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {r n : ℕ}
    {D : LineAtlas i r} {J : Type} {U : J → Opens Y}
    {j k : J} {a b c p : Y} {x : X}
    {M : Modules.Mod AX.object.space.toRingedSpace}


namespace Cover

theorem exact_of_flat [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    (P : Cover D n U) (hi : ClosedEmbedding.Presentation i) (h : FlatNear i D.M) :
    ∃ u, P.FixedFrame u ∧ ∀ j k p, p ∈ U j → p ∈ U k → ∀ᶠ x in 𝓝 (i.val.base p),
      u j x = transition P.N j k p • u k x := by
  let : T2Space Y := (show Topology.IsClosedEmbedding (show Y → X from i.val.base)
    from hi.closed).toIsEmbedding.t2Space
  obtain ⟨E,he⟩ := (LineAtlas.Reframe.parallel_iff D).mp h
  obtain ⟨u,hu⟩ := P.select_parallel E he
  refine ⟨u,?_,?_⟩
  · intro j p hp
    exact P.normalized_phase E hp (E.center p) (hu j p hp p (E.center p))
  · intro j k p hj hk
    filter_upwards [hu j p hj p (E.center p),hu k p hk p (E.center p)] with x hx hy
    rw [hx,hy,P.read hj hk,smul_smul,E.mul_phase (P.sub j p hj) (P.sub k p hk) (E.center p)]

end Cover

end
end KT3.CI
#print axioms KT3.CI.Cover.exact_of_flat
