import JetRealization
import Lemma24Extended
import Section41Intrinsic

/-! # The hypersurface argument from infinite type to convergence

The hypothesis on the chosen charts is exactly the existence of one
system of each type. The formal family and all coefficient bounds are
outputs. The inner cover also carries the extended coefficients. -/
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

open ANNS.ChapterII.Ringed ANNS.ChapterIII.ComplexGeometry
open KT3.IdealSequence KT3.StructureDual HolBundle
attribute [local instance] AnalyticGeometry.Picard.Torus.complexOnO
open AnalyticGeometry.Picard.Torus (realEquiv)

namespace KT3.LaurentFamily
noncomputable section

open KahlerOne
variable {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [PreconnectedSpace X]
  [ConnectedSpace Y]
  {J Q : Type} {U : J → Opens Y} {A : Atlas Y} {AX : Atlas X}
  {q : ℕ} {bx : AX.Pure (q+1+1)} (by' : A.Pure (q+1)) {i : A.object ⟶ AX.object}

variable (hi : ClosedEmbedding.Presentation i)
  (gx : Fundamental.Metric bx) (hx : gx.Kahler)

open SerreRestriction NormalCover Laurent Leading
open Transverse
open AnalyticGeometry.Potentials.FlatLines HolBundle ANNS.ChapterIII.ComplexTangent
open StepTwo
set_option synthInstance.maxSize 65536


open KT3.LocalChoice StepTwo.ProductCover

include hx in
theorem section_4_from_infinite_type (hf : HasFlatStructure (normalLine hi bx by'))
    (noExt : Nonextension hi bx by') :
    letI : T2Space Y := (show Topology.IsClosedEmbedding (show Y → X from i.val.base)
      from hi.closed).toIsEmbedding.t2Space
    letI : CompactSpace Y := (show Topology.IsClosedEmbedding (show Y → X from i.val.base)
      from hi.closed).compactSpace
    ∃ (D : Selection i (q+1) (tubeDomain hi gx by')) (M : Edges D.W Torus)
      (_cl : Cech.Closed M)
      (hn : D.product.Normalized (FlatTrace.restrict i.val.base D.product.trace M))
      (C ρ r : ℝ), 0 < C ∧ 0 < ρ ∧ ρ < D.R ∧ Disk C ρ r ∧
      D.product.BundleBound D.cover C ρ ∧
      (D.product.InfiniteIdealType (FlatTrace.restrict i.val.base D.product.trace M) →
        ∃! f, D.product.FormalCorrection (FlatTrace.restrict i.val.base D.product.trace M) f ∧
          D.product.CompatibleJets (FlatTrace.restrict i.val.base D.product.trace M) f ∧
          D.product.Converges hn f C ρ r ∧ D.product.DefiningSystem M f r D.V ∧
          D.product.Realizes f ∧ ExtendsCoefficients A
            (shrinkFamily (V := D.inner) D.extension.inner f)) := by
  have closed : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := closed.toIsEmbedding.t2Space
  let : CompactSpace Y := closed.compactSpace
  obtain ⟨D,M,cl,hn,R,ρ₀,C,ρ,r,_,_,hle,_,_,hs,hC,hρ,hcap,hr,hb,_,solve⟩ :=
    section_4_1_intrinsic by' hi gx hx hf noExt
  refine ⟨D,M,cl,hn,C,ρ,r,hC,hρ,hcap.trans_lt ((lt_min_iff.mp hs).1.trans hle),hr,hb,?_⟩
  intro h
  have c := FlatTrace.closed i.val.base D.product.trace M cl
  have nt := D.product.normal_nontorsion by' hi D.cover _ c hn noExt
  obtain ⟨f,ha,hu⟩ := D.product.lemma_2_4_hypersurface by' hi D.cover _ c hn nt h
  obtain ⟨cv,defining⟩ := solve f ha.finite
  exact ⟨f,⟨ha,D.product.compatible_jets ha,cv,defining,
    D.product.realizes hn hC hρ cv.estimate ha,D.product.shrink_extends D.extension.inner f ha.finite⟩,
    fun g hg => hu g hg.1⟩

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.section_4_from_infinite_type
