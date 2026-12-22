import TwistedGreenStep
import CLPTIdeal

/-! # §4.2. Smooth dependence of the Green operator in Step 1 -/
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
variable {X Y : TopCat.{0}} [CompactSpace X] [T2Space X] [SecondCountableTopology X]
  [CompactSpace Y] [T2Space Y]
  {A : Atlas Y} {AX : Atlas X}
  {q : ℕ} {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)} {i : A.object ⟶ AX.object}

variable (hi : ClosedEmbedding.Presentation i)
  (gx : Fundamental.Metric bx) (hx : gx.Kahler)
  (gy : Fundamental.Metric by')

open ANNS ANNS.SmoothBundle ANNS.SmoothBundle.CoordinateCover Bundle
open scoped ContDiff Manifold
attribute [local instance] KahlerOne.finite

open SerreRestriction NormalCover Laurent Leading
open Transverse
set_option synthInstance.maxSize 65536

open StepTwo SobolevMatch HolBundle.Presentation

/-- With the vanishing in Lemma 4.3, take the conjugate of the lifted
holomorphic one-form as perturbation. The smooth inverse is realized
in the ANNS bundle of forms by its actual local differential operators. -/
theorem green_4_1 [ConnectedSpace X] [ConnectedSpace Y]
    (h : (CanonicalDual.dualPresentation (idealLine hi bx by')).Metric)
    (flat : AnalyticGeometry.SpaceBundle.Flat.definition_2_123 A.object (IntrinsicNormal.normal hi bx by').sheaf 1)
    (nt : ∀ d : ℕ, 0 < d → d • Line.cl (IntrinsicNormal.normal hi bx by') ≠ 0) :
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    letI : MeasurableSpace X := borel X
    letI : BorelSpace X := ⟨rfl⟩
    letI := Atlas.Paired.charted bx
    letI := Atlas.Paired.smooth bx ∞
    let L := CanonicalDual.dualPresentation (idealLine hi bx by')
    let D := FormTopology.canonical L
    letI := FrameTransition.smooth_native bx D (q+1+1) (q+1)
    let C := FrameTransition.coverNative bx D (q+1+1) (q+1)
    let T := FrameTransition.frames bx D (q+1+1) (q+1)
    let K := T.operatorsFromForms D gx h (poleParameter hi gx hx gy) le_rfl
      (FrameTransition.frames_preserving bx D (q+1+1) (q+1))
    ∃ P, K.frames.SmoothGreen C P := by
  intro L D C T K
  have hw := (CI.CLPT.lemma_4_3 hi by' gx hx flat nt).2.2.2
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let := Atlas.Paired.charted bx
  let := Atlas.Paired.smooth bx ∞
  let := FrameTransition.smooth_native bx D (q+1+1) (q+1)
  obtain ⟨P⟩ := SquareSmoothPartition.exists_of_open_cover (E := Atlas.Paired.Model (q+1+1))
    (fun j => (C.chart j).source) (fun j => (C.chart j).open_source) C.covers
  exact ⟨P,green_product hi gx hx gy C P h D T K
    (FrameTransition.frames_preserving bx D (q+1+1) (q+1)) hw⟩

end
end KT3.LaurentFamily
#print axioms KT3.LaurentFamily.green_4_1
