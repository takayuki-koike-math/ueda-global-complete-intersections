import FlatUnion
import FlatExtensionProduct
import FlatExtensionTube
import FramedSections

/-! # Extending a given flat line to the union of the product neighborhoods -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
open KT3.IdealSequence
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.SerreRestriction.StepTwo.ProductCover
noncomputable section
open KT3.FlatExtension
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {J : Type} {U : J → Opens Y}
    {n : ℕ} (P : ProductCover i U n) (cov : iSup U = ⊤)
    (L : HolBundle.Object A 1)

abbrev Lift := FlatPicard.OnUnion (Atlas.regular_of_morphism i) P.trace cov L

structure UnitLift (P : ProductCover i U n) (cov : iSup U = ⊤) (L : HolBundle.Object A 1) where
  lift : P.Lift cov L
  basis : FlatPicard.Parallel lift.line (covers P.W)

def Supplies : Prop :=
  ∀ F : HolBundle.Object A 1, HasFlatStructure F →
    Nonempty (P.Lift cov F) ∧ ∀ D : P.Lift cov F,
      Nonempty (FlatPicard.Parallel D.line (covers P.W))

theorem unit_lift (h : P.Supplies cov) (hl : HasFlatStructure L) :
    Nonempty (P.UnitLift cov L) := by
  obtain ⟨⟨D⟩,t⟩ := h L hl
  exact ⟨⟨D,(t D).some⟩⟩

theorem supplies_of_retraction {R : ℝ} (hP : P.HasProducts R)
    (hc : ∀ j, Convex ℝ (P.d j '' (U j : Set Y))) (hne : ∀ j, (U j : Set Y).Nonempty)
    (r : X → Y) (hr : ContinuousOn r (↑(iSup P.W) : Set X))
    (hid : ∀ p, r (i.val.base p) = p) : P.Supplies cov := by
  intro F hF
  exact ⟨FlatPicard.on_union (Atlas.regular_of_morphism i) P.trace cov F hF r hr hid,
    fun D => FlatPicard.in_frames (Atlas.regular_of_morphism i) P.trace cov D
      (P.product_contractible hP hc hne)⟩

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {q : ℕ} {bx : AX.Pure (q+1+1)} (P : ProductCover i U (q+1))
    (hi : ClosedEmbedding.Presentation i) (gx : Fundamental.Metric bx) (by' : A.Pure (q+1))

theorem supplies_of_tube {R : ℝ} (hP : P.HasProducts R)
    (hc : ∀ j, Convex ℝ (P.d j '' (U j : Set Y))) (hne : ∀ j, (U j : Set Y).Nonempty)
    (ht : iSup P.W ≤ tubeDomain hi gx by') : P.Supplies cov :=
  P.supplies_of_retraction cov hP hc hne (projection hi gx by')
    ((projection_on_tube hi gx by').mono ht) (projection_image hi gx by')

end
end KT3.SerreRestriction.StepTwo.ProductCover
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.unit_lift
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.supplies_of_retraction
#print axioms KT3.SerreRestriction.StepTwo.ProductCover.supplies_of_tube
