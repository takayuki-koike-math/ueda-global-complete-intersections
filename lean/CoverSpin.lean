import UniformOriented
import ContinuousTransition

/-! # Rotations in a finite system of oriented normal charts -/
namespace KT3.SerreRestriction
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ManifoldExteriorDerivative
open StructureDual CanonicalDual IdealSequence SerreTube KahlerOne
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000

variable {X Y : TopCat.{0}}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily
variable (by' : A.Pure (q+1))
open ANNS.BoxFormStokes

namespace NormalCover
variable {hi gx by'} (F : NormalCover hi gx by')


/-- The only candidate for the rotation from frame b to frame a. -/
def change (a b : Fin F.count) (y : Y) : ℂ := by
  letI := by'.charted
  letI := bx.charted
  letI := bx.real ∞
  exact ((F.V a).e.symm ((F.V b).e (y,1))).2

theorem change_one (a b : Fin F.count) (y : Y) :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    (F.V b).e (y,1) = (F.V a).e (y,F.change a b y) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  have h : ((F.V a).e.symm ((F.V b).e (y,1))).1 = y :=
    (AngularFrame.base_symm (F.V a) _).trans ((F.V b).base _)
  have he : (F.V a).e.symm ((F.V b).e (y,1)) = (y,F.change a b y) :=
    Prod.ext h rfl
  exact ((F.V a).e.apply_symm_apply _).symm.trans (congrArg (F.V a).e he)

theorem change_unit (a b : Fin F.count) (y : Y) : ‖F.change a b y‖ = 1 := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  rw [← show normalLength gx.nativeMetric ((F.V a).e (y,F.change a b y)) =
    ‖F.change a b y‖ from (F.V a).length _, ← F.change_one]
  exact ((F.V b).length (y,1)).trans norm_one

theorem change_continuous (a b : Fin F.count) :
    ContinuousOn (F.change a b) (F.S a ∩ F.S b) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  have he : Topology.IsEmbedding (fun y : Y => (show X from i.val.base y)) := hi.closed.toIsEmbedding
  let : T2Space Y := he.t2Space
  let : T2Space (TangentBundle 𝓘(ℝ,H (q+1+1)) X) := NormalGeometry.tangent_hausdorff
  exact FiberRotation.continuous_factor
    (fun y hy => (F.oriented a).regular y hy.1)
    (fun y hy => (F.oriented b).regular y hy.2 1) (F.V a).e.injective
    (fun y _ => F.change_unit a b y) (fun y _ => F.change_one a b y)

def Rotations : Prop :=
  letI := by'.charted
  letI := bx.charted
  letI := bx.real ∞
  ∀ a b, ∀ y ∈ F.S a ∩ F.S b, ∀ z : ℂ,
    (F.V b).e (y,z) = (F.V a).e (y,z * F.change a b y)

def unit (a : Fin F.count) := F.selection.factor F.change a

theorem unit_norm (a : Fin F.count) (y : Y) : ‖F.unit a y‖ = 1 :=
  F.selection.factor_unit (fun a b y _ => F.change_unit a b y) a y

theorem unit_measurable [MeasurableSpace Y] [OpensMeasurableSpace Y] (a : Fin F.count) :
    Measurable (F.unit a) := F.selection.measurable_factor F.change_continuous a

def adjusted (a : Fin F.count) : Angle (i := i) gx by' := by
  letI := by'.charted
  letI := bx.charted
  letI := bx.real ∞
  exact F.frame.spin (F.unit a) (F.unit_norm a)

theorem adjusted_eq (h : F.Rotations) (a : Fin F.count) :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    ∀ y ∈ F.S a, ∀ z : ℂ, (F.adjusted a).e (y,z) = (F.V a).e (y,z) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  exact fun y hy z => AngularFrame.joint_local F.selection F.V
    (fun a b y _ => F.change_unit a b y) h hy z

theorem adjusted_oriented (h : F.Rotations) (a : Fin F.count) :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    (F.adjusted a).Oriented bx.positiveAtlas (F.point a) (F.S a) F.r := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  exact (F.oriented a).transfer (F.adjusted_eq h a)

end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.change_unit
#print axioms KT3.SerreRestriction.NormalCover.unit_measurable
#print axioms KT3.SerreRestriction.NormalCover.adjusted_oriented
