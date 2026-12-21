import NormalNegative
import NormalNegativeUnion
import ProductPoleSections

/-! # The flat extension of the inverse power with the specified transition germs -/
open CategoryTheory TopologicalSpace
open scoped Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterIII.ComplexGeometry HolBundle FiberExpansion
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7200
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

open Filter
open scoped Topology
open KT3.LaurentFamily KT3.FlatExtension

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section

variable {X Y : TopCat.{0}} [CompactSpace X] [T2Space X]
    {AX : Atlas X} {A : Atlas Y} {i : A.object ⟶ AX.object}
    {J : Type} {U : J → Opens Y} {q : ℕ} {bx : AX.Pure (q+1+1)}
    (P : ProductCover i U (q+1)) (by' : A.Pure (q+1))
    (hi : ClosedEmbedding.Presentation i)
    (cov : iSup U = ⊤) (M : Edges P.W Torus) (cl : Cech.Closed M)
    (hn : P.Normalized (FlatTrace.restrict i.val.base P.trace M))

include hn cl in
theorem negative_lift_on (m : ℕ) :
    ∃ D : P.UnitLift cov (Line.dual (Line.power (normalLine hi bx by') m)),
      ∀ j k x, x ∈ P.W j ⊓ P.W k →
        D.tau j k x = (transition M j k x)⁻¹ ^ m := by
  let L := Line.dual (Line.power (normalLine hi bx by') m)
  have he := P.negative_picard (bx := bx) by' hi cov _ (FlatTrace.closed i.val.base P.trace M cl) hn m
  obtain ⟨E,B,eq⟩ := FlatPicard.fromEdges (Atlas.regular_of_morphism i) P.trace cov L
    (negative M m) (negative_closed cl m) he
  let D : P.UnitLift cov L := ⟨E,B⟩
  refine ⟨D,?_⟩
  intro j k x hx
  rw [D.tau_eq _ _ _ hx]
  change transition (inflate P.W B.edge) j k x = _
  rw [eq,negative_transition]

include hn cl in
theorem negative_lift (m : ℕ) :
    ∃ D : P.UnitLift cov (Line.dual (Line.power (normalLine hi bx by') m)),
      ∀ j k y, y ∈ U j → y ∈ U k →
        ∀ᶠ x in 𝓝 (show X from i.val.base y),
          D.tau j k x = transition (negative (FlatTrace.restrict i.val.base P.trace M) m) j k y := by
  obtain ⟨D,hd⟩ := P.negative_lift_on (bx := bx) by' hi cov M cl hn m
  refine ⟨D,?_⟩
  intro j k y hj hk
  have hx : i.val.base y ∈ P.W j ⊓ P.W k := ⟨(P.trace j y).mpr hj,(P.trace k y).mpr hk⟩
  filter_upwards [(P.W j ⊓ P.W k).isOpen.eventually_mem hx,
    FlatTrace.germ i.val.base P.trace M j k y hj hk] with x h hx'
  rw [hd _ _ _ h,negative_transition,hx']

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.negative_lift_on
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.negative_lift
