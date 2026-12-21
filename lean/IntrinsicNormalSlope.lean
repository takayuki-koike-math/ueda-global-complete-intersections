import IntrinsicNormalCoordinates
import IntrinsicNormalReal
import OrientedSlope

/-! # The principal slope is evaluation on the geometric normal vector -/
namespace KT3.IntrinsicNormal
open CategoryTheory TopologicalSpace Filter Set Function
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent.Frame
open ANNS.ChapterIII.ComplexGeometry HolBundle Presentation
open ANNS.ChapterIII.ComplexTangent AnalyticGeometry.Adjunction
open KT3.IdealSequence KT3.SerreRestriction KT3.LaurentFamily
open scoped Topology Classical Manifold ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536


open ANNS.NormalTube ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ManifoldExteriorDerivative
open StructureDual CanonicalDual IdealSequence SerreTube KahlerOne
open ANNS ANNS.BoxFormStokes KT3.Normal MovingChart

variable {X Y : TopCat.{0}}
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} {hi : ClosedEmbedding.Presentation i}
    {gx : Fundamental.Metric bx}
    (F : NormalCover hi gx by') (k : Fin F.count)
    (Q : ResidueStalks.Patch i bx by') (j : letI := bx.charted; (centers bx).Index)
    {Z : Type} (c : Z → Y)

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] in
theorem read_center (x : X) (v : realTangent bx x) :
    (TA bx).data.read x x (toComplex bx x v) =
      (letI := bx.charted; tangentSpaceCastModel 𝓘(ℝ,H (q+1+1)) x v) := by
  let := bx.charted
  rw [read_velocity bx x x (bx.mem x)]
  let d := bx.coord x
  have he : (d.symm.trans d : H (q+1+1) → H (q+1+1)) =ᶠ[𝓝 (d x)] id :=
    (d.open_target.eventually_mem (d.map_source (bx.mem x))).mono fun _ hz => d.right_inv hz
  rw [Atlas.Pure.velocity,he.fderiv_eq,fderiv_id]
  rfl

theorem slope_project (x : Z) (hk : c x ∈ F.S k)
    (hm : i.val.base (c x) ∈ domain Q j) (v : ℂ) :
    F.slope k Q j c x v =
      coordinate hi bx by' Q.a (c x) hm.2
        (project i bx by' (c x) (toComplex bx _ (F.normalVelocity k (c x) v))) := by
  rw [F.slope_grad k Q j c x hk hm v]
  apply Eq.symm
  refine (read_project hi bx by' Q.a (c x) hm.2 _ (bx.mem _) _).trans ?_
  rw [read_center]
  rfl

theorem slope_plane (x : Z) (hk : c x ∈ F.S k)
    (hm : i.val.base (c x) ∈ domain Q j) (v : ℂ) :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    F.slope k Q j c x v =
      coordinate hi bx by' Q.a (c x) hm.2
        (RealFiber.plane bx by' (c x) gx.nativeMetric (ResidueStalks.immersion hi).regular
          ⟨F.normalVelocity k (c x) v,F.velocity_mem k (c x) hk v⟩) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  rw [RealFiber.plane_apply]
  exact slope_project F k Q j c x hk hm v

end
end KT3.IntrinsicNormal
#print axioms KT3.IntrinsicNormal.read_center
#print axioms KT3.IntrinsicNormal.slope_project
#print axioms KT3.IntrinsicNormal.slope_plane
