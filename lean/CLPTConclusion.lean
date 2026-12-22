import CLPTVanishing
import CLPTSmallExtension
import CLPTGaugeTransport
import NonTorsionExtension

/-! # The extending-power case from the two comparisons of forms -/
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

    [MeasurableSpace X] [BorelSpace X]
    {M : Modules.Mod AX.object.space.toRingedSpace} {s : Fin 1 → Descent.Frame.sec M ⊤}

theorem of_gauges
    (flat : SpaceBundle.Flat.definition_2_123 A.object (IntrinsicNormal.normal hi bx by').sheaf 1)
    (hM : Modules.Invertible M) (tr : IsTransverse i bx s) (hz : NoOtherZeros i s)
    (hinf : InfiniteType i s)
    (nt : ∀ d : ℕ, 0 < d → d • Line.cl (IntrinsicNormal.normal hi bx by') ≠ 0)
    (k : ℕ) (hk : 0 < k) (F : HolBundle.Object AX 1) (hf : HasFlatStructure F)
    (iso : Isomorphic (F.data.pullObject (ResidueStalks.immersion hi).regular)
      (Line.power (normalLine hi bx by') k))
    (ht : ∀ a : Space gx, GaugeTransport hi by' gx hx a) :
    FlatNear i (Line.dual (idealLine hi bx by')).sheaf := by
  have he : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := he.toIsEmbedding.t2Space
  let : CompactSpace Y := he.compactSpace
  let : SecondCountableTopology Y := he.toIsEmbedding.secondCountableTopology
  obtain ⟨D,⟨N,_,cl,hn,_⟩,_⟩ := LocalChoice.coordinates_2_3 hi by' gx flat
  let R := FlatTrace.restrict i.val.base D.product.trace N
  have c : Cech.Closed R := FlatTrace.closed i.val.base D.product.trace N cl
  have hc := normal_character by' hi D.product D.cover R c hn (bx := bx)
  have hs := solvable_near hi by' gx hx flat nt
  obtain ⟨m,hm,a,ha,h⟩ := small_extension gx hx hi (normalLine hi bx by') hc k hk F hf iso
    (S := {a | Solvable hi by' gx hx a}) hs
  have ht' := vanish_of_gauge hi by' gx hx a (ht a) ha
  exact of_vanishing hi bx by' D.product D.cover c
    (product_infinite_type D hn hi by' hM tr hz hinf) m hm (gauge gx hx a) h ht'

end
end KT3.CI.CLPT
#print axioms KT3.CI.CLPT.of_gauges
