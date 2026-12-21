import AxisIdealImmersion
import ResiduePatch

/-! # The base chart of an adapted ambient ideal coordinate -/
open CategoryTheory Filter Set
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent

namespace KT3.LocalChoice
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5800
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {q : ℕ} (hi : ClosedEmbedding.Presentation i)
    (by' : A.Pure (q+1)) (p : Y) (c : OpenPartialHomeomorph X (H (q+1+1)))
    (hc : AX.Admits ⟨q+1+1,c⟩) (hp : i.val.base p ∈ c.source)
    (hz : ∀ᶠ y in 𝓝 p, Slice.last (q+1) 1 (c (i.val.base y)) 0 = 0)

include hi by' hc hp hz in
theorem axisChart_full :
    ∃ d : OpenPartialHomeomorph Y (H (q+1)), A.Admits ⟨q+1,d⟩ ∧ p ∈ d.source ∧
      ∀ y ∈ d.source, i.val.base y ∈ c.source ∧ c (i.val.base y) = Slice.incl (q+1) 1 (d y) := by
  refine immersion_axis (ResidueStalks.immersion hi p) (by'.admitted p) (by'.mem p) hc hp ?_
  filter_upwards [hz] with y hy
  funext k
  fin_cases k
  exact hy

include hi by' hc hp hz in
theorem axisChart :
    ∃ d : OpenPartialHomeomorph Y (H (q+1)), A.Admits ⟨q+1,d⟩ ∧ p ∈ d.source ∧
      ∀ᶠ y in 𝓝 p, (Slice.blocks (q+1) 1 (c (i.val.base y))).1 = d y := by
  obtain ⟨d,hd,hp',he⟩ := axisChart_full hi by' p c hc hp hz
  refine ⟨d,hd,hp',?_⟩
  filter_upwards [d.open_source.mem_nhds hp'] with y hy
  rw [(he y hy).2]
  exact Slice.first_incl _

end
end KT3.LocalChoice
#print axioms KT3.LocalChoice.axisChart_full
#print axioms KT3.LocalChoice.axisChart
