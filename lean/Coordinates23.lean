import IdealAmbientPhase
import IdealOverlapRadii
import FlatExtensionTube

/-! # The hypersurface case of the local coordinate setup

This construction only needs flatness of the normal line. In particular
the exclusion of extensions of its positive powers is not used. -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Classical Topology
noncomputable section
namespace KT3.LocalChoice
open IdealSequence SerreRestriction StepTwo DivisorSystem CoordinateChoice
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {n : ℕ} {p : Y} {G T : Opens X}
    {b : Descent.Frame (sheaf i) G}

open ResidueStalks
namespace Selection
variable (D : Selection i n T)

open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable [T2Space Y]


def AmbientEquations : Prop :=
  ∃ (M : Edges D.W Torus) (a : Fin D.m → Fin D.m → X → ℂ),
    Cech.Closed M ∧ D.product.Normalized (FlatTrace.restrict i.val.base D.product.trace M) ∧
    (∀ j k x, x ∈ D.W j ⊓ D.W k →
      (∀ᶠ z in 𝓝 x, transition M j k z = transition M j k x) ∧
      ‖transition M j k x‖ = 1 ∧ AX.Good (a j k) x ∧
      transition M j k x * D.product.w k x = (1 + a j k x) * D.product.w j x) ∧
    ∀ j k y, y ∈ D.U j → y ∈ D.U k → a j k (i.val.base y) = 0

theorem equations (r : X → Y) (hr : ContinuousOn r (↑(iSup D.W) : Set X))
    (hid : ∀ y, r (i.val.base y) = y) : D.AmbientEquations := by
  obtain ⟨M,hM,hn⟩ := D.extend_phases r hr hid
  exact ⟨M,D.correction M,hM,hn,fun j k x hx =>
    ⟨D.phase_local M j k x hx,point_norm _,D.correction_good M j k x hx,
      D.coordinate_identity M j k x hx⟩,D.correction_zero M hn⟩

end Selection

open AnalyticGeometry.Potentials.FlatLines LaurentFamily
variable [CompactSpace X] [T2Space X] [ConnectedSpace Y] {q : ℕ}
    (hi : ClosedEmbedding.Presentation i) {bx : AX.Pure (q+1+1)}
    (by' : A.Pure (q+1)) (gx : Fundamental.Metric bx)

theorem coordinates_2_3 (hf : HasFlatStructure (normalLine hi bx by')) :
    letI : T2Space Y := (show Topology.IsClosedEmbedding (show Y → X from i.val.base)
      from hi.closed).toIsEmbedding.t2Space
    letI : CompactSpace Y := (show Topology.IsClosedEmbedding (show Y → X from i.val.base)
      from hi.closed).compactSpace
    ∃ D : Selection i (q+1) (tubeDomain hi gx by'),
      D.AmbientEquations ∧ iSup D.inner = ⊤ ∧
      (∀ j, closure (D.inner j : Set Y) ⊆ (D.U j : Set Y)) ∧
      (∀ j, closure (D.W j : Set X) ⊆ (D.larger j : Set X)) ∧
      D.product.HasProducts D.R ∧
      ∃ R ρ₀ : ℝ, 0 < R ∧ R < D.R ∧ D.product.OverlapDiscs D.V R ∧
        0 < ρ₀ ∧ ρ₀ < min R ((1/2 : ℝ)*R) := by
  have closed : Topology.IsClosedEmbedding (show Y → X from i.val.base) := hi.closed
  let : T2Space Y := closed.toIsEmbedding.t2Space
  let : CompactSpace Y := closed.compactSpace
  obtain ⟨D⟩ := LocalChoice.select hi bx by' hf (mem_tubeDomain hi gx by')
  exact ⟨D,D.equations (projection hi gx by') ((projection_on_tube hi gx by').mono D.inside)
    (projection_image hi gx by'),D.cover_inner,D.extension.inner,
    D.closure_inside,D.hasProducts,D.radii⟩

end KT3.LocalChoice
end
#print axioms KT3.LocalChoice.Selection.equations
#print axioms KT3.LocalChoice.coordinates_2_3
