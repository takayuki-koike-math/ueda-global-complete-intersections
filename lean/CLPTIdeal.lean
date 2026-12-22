import Proposition41Intrinsic
import StepOneClasses

/-! # Lemma 4.3 under the intrinsic non-torsion hypothesis

The normal character is tested only against zero. This keeps the lemma
available when a positive power extends to the ambient manifold. -/

open CategoryTheory TopologicalSpace Filter
open scoped Topology Classical
open ANNS.ChapterIII ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII.FiberExpansion
attribute [local instance] OrderedCech.has_ext Cech.realModule
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual HolBundle
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO

namespace KT3.CI.CLPT
noncomputable section

open KahlerOne LaurentFamily SerreRestriction SerreRestriction.StepTwo
open AnalyticGeometry AnalyticGeometry.Potentials.FlatLines
variable {X Y : TopCat.{0}} [T2Space X] [SecondCountableTopology X]
    [CompactSpace X] [ConnectedSpace X] [ConnectedSpace Y]
    {A : Atlas Y} {AX : Atlas X} {i : A.object ⟶ AX.object}
    {q : ℕ} {bx : AX.Pure (q+1+1)}
    (hi : ClosedEmbedding.Presentation i) (by' : A.Pure (q+1))
    (gx : Fundamental.Metric bx) (hx : gx.Kahler)
    (flat : SpaceBundle.Flat.definition_2_123 A.object (IntrinsicNormal.normal hi bx by').sheaf 1)
    (nt : ∀ d : ℕ, 0 < d → d • Line.cl (IntrinsicNormal.normal hi bx by') ≠ 0)

include hi by' gx hx flat nt

/-- Restriction of one-forms and the two vanishings of Lemma 4.3. -/
theorem lemma_4_3 :
    Function.Injective (KahlerOne.sections i bx by') ∧
    Function.Injective (holLinear i) ∧
    Subsingleton (Serre.Group AX (IdealSequence.sheaf i) 1) ∧
    Subsingleton (Serre.Group AX (pole i bx) (q+1)) := by
  have he : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := he.toIsEmbedding.t2Space
  let : CompactSpace Y := he.compactSpace
  let : SecondCountableTopology Y := he.toIsEmbedding.secondCountableTopology
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let gy := InducedMetric.induced by' (ResidueStalks.immersion hi) gx
  have hy := InducedMetric.induced_kahler by' (ResidueStalks.immersion hi) gx hx
  obtain ⟨D,⟨M,_,cl,hn,_⟩,_⟩ := LocalChoice.coordinates_2_3 hi by' gx flat
  let N := FlatTrace.restrict i.val.base D.product.trace M
  have c : Cech.Closed N := FlatTrace.closed i.val.base D.product.trace M cl
  have hclass := normal_character by' hi D.product D.cover N c hn (bx := bx)
  have nz : ∀ m : ℕ, 0 < m → ∀ z : ℤ,
      (0 : ℤ →+ Cech.Class Y Torus) z ≠ m • Cech.classOf D.cover N c := by
    intro m hm z e
    apply nt m hm
    have eq := congrArg (sheafI A.object) (show (0 : Cech.Class Y Torus) =
      m • Cech.classOf D.cover N c from e)
    rw [map_zero,map_nsmul] at eq
    change m • Line.cl (normalLine hi bx by') = 0
    rw [← hclass]
    exact eq.symm
  let E := D.extension
  let B : D.product.Compatible D.V := ⟨E.changes,E.base_eq,E.factor_eq⟩
  let F := B.family D.cover hn c D.full
  obtain ⟨j,hj⟩ := D.full (Classical.arbitrary Y)
  let charts := (D.product.formRead by' gx hx).build hi (F := F) hn (E.inner j (subset_closure hj))
  have := KahlerOne.finite gy
  let sq := KahlerOne.square i gx hx gy hy (KahlerOne.sections i bx by')
    (KahlerOne.compat_sections i gx hx gy hy)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := F.lemma43 (0 : ℤ →+ Cech.Class Y Torus) nz sq
    (charts.toFormCharts gx hx gy) hi by' gx (compareDirect i) (compare_restrict i)
  exact ⟨fun _ _ h => h₁ (congrArg (holomorphic gy).symm h),h₂,h₃,h₄⟩

theorem ideal_zero : Subsingleton (Serre.Group AX (IdealSequence.sheaf i) 1) :=
  (lemma_4_3 hi by' gx hx flat nt).2.2.1

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.lemma_4_3
#print axioms KT3.CI.CLPT.ideal_zero
