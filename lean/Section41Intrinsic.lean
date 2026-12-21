import Proposition41Intrinsic
import Section41Fixed
import CorrectionDefining

/-! # From Proposition 4.1 to convergence and linearized defining functions

The ambient cover, coefficient estimate and disk are chosen before any
finite inverse system is supplied. Existence of such a system is the
separate formal correction problem in §2.4.
-/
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
theorem section_4_1_intrinsic (hf : HasFlatStructure (normalLine hi bx by'))
    (noExt : Nonextension hi bx by') :
    letI : T2Space Y := (show Topology.IsClosedEmbedding (show Y → X from i.val.base)
      from hi.closed).toIsEmbedding.t2Space
    letI : CompactSpace Y := (show Topology.IsClosedEmbedding (show Y → X from i.val.base)
      from hi.closed).compactSpace
    ∃ (D : Selection i (q+1) (tubeDomain hi gx by')) (M : Edges D.W Torus)
      (_cl : Cech.Closed M)
      (hn : D.product.Normalized (FlatTrace.restrict i.val.base D.product.trace M))
      (R ρ₀ C ρ r : ℝ),
      D.product.Supplies D.cover ∧ 0 < R ∧ R < D.R ∧ D.product.OverlapDiscs D.V R ∧
      0 < ρ₀ ∧ ρ₀ < min R ((1/2 : ℝ)*R) ∧
      0 < C ∧ 0 < ρ ∧ ρ ≤ ρ₀ ∧ Disk C ρ r ∧
      D.product.BundleBound D.cover C ρ ∧ PowerBound (D.product.tests hn) C ρ ∧
      ∀ f : Site D.U → ℕ → ℂ,
        D.product.FiniteSystem f (FlatTrace.restrict i.val.base D.product.trace M) →
        D.product.Converges hn f C ρ r ∧ D.product.DefiningSystem M f r D.V := by
  have closed : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := closed.toIsEmbedding.t2Space
  let : CompactSpace Y := closed.compactSpace
  obtain ⟨D,⟨M,_,cl,hn,_⟩,sup,R,ρ₀,hR,hle,hd,h₀,hs,hb⟩ :=
    proposition_4_1_intrinsic by' hi gx hx hf noExt
  obtain ⟨C,ρ,hC,hρ,hcap,h⟩ := (D.product.bundleEstimate_iff (cov := D.cover) ρ₀).mp hb
  have b := D.product.power_bundle by' hi D.cover M cl hn noExt hC h
  obtain ⟨r,hr⟩ := disk_exists hC hρ
  refine ⟨D,M,cl,hn,R,ρ₀,C,ρ,r,sup,hR,hle,hd,h₀,hs,hC,hρ,hcap,hr,h,b,?_⟩
  intro f hsyst
  have cv := D.product.convergence D.cover hn hC hρ hr b f hsyst
  exact ⟨cv,D.product.defining_system M f r hi D.full D.extension.inner
    hC hρ hr.1 cv.estimate hn hsyst⟩

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.section_4_1_intrinsic
