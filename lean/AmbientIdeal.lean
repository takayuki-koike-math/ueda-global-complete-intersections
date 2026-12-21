import AmbientIdealCoordinates
import IdealSubmersion

/-! # The equation of a chosen ideal frame as an ambient coordinate -/

open CategoryTheory Filter TopologicalSpace
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6400

namespace KT3.LocalChoice
noncomputable section
open ANNS.ChapterII ANNS.ChapterII.Ringed IdealSequence
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {q : ℕ} (hi : ClosedEmbedding.Presentation i)
    (bx : AX.Pure (q+1+1)) (by' : A.Pure (q+1)) (p : Y) {G : Opens X}
    (b : Descent.Frame (sheaf i) G) (hp : i.val.base p ∈ G)

include hi bx by' hp

theorem ambient_source :
    ∃ c : OpenPartialHomeomorph X (H (q+1+1)), AX.Admits ⟨q+1+1,c⟩ ∧
      i.val.base p ∈ c.source ∧ c.source ⊆ (G : Set X) ∧ c (i.val.base p) = 0 ∧
      ∀ x ∈ c.source, Atlas.extend (eqn b) x = Slice.last (q+1) 1 (c x) 0 :=
  scalar_chart bx (G.isOpen.mem_nhds hp) (Atlas.extend_good (eqn b) hp)
    (IdealSequence.zero p hp b)
    (SerreRestriction.StepTwo.chart_grad hi b bx by' hp (bx.mem _))

theorem ambient_chart :
    ∃ c : OpenPartialHomeomorph X (H (q+1+1)), AX.Admits ⟨q+1+1,c⟩ ∧
      i.val.base p ∈ c.source ∧ ∀ᶠ x in 𝓝 (show X from i.val.base p),
        Atlas.extend (eqn b) x = Slice.last (q+1) 1 (c x) 0 := by
  obtain ⟨c,hc,hx,_,_,hl⟩ := ambient_source hi bx by' p b hp
  exact ⟨c,hc,hx,(c.open_source.eventually_mem hx).mono hl⟩

end
end KT3.LocalChoice
#print axioms KT3.LocalChoice.ambient_source
#print axioms KT3.LocalChoice.ambient_chart
