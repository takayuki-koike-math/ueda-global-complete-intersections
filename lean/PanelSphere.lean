import GluedLimits

/-! # The selected pieces parametrize the common metric sphere exactly once -/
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

open ANNS.BoxFormStokes


open KT3.Normal MovingChart

namespace NormalCover
variable {hi gx} (F : NormalCover hi gx by')

open Set ANNS.FiberRotation
variable (gy : Fundamental.Metric by')


open MeasureTheory
namespace Panels
variable {F gy} (P : Panels F gy)
open KT3.SerreTube.Face ANNS.ChapterIII
variable {s : ℝ}

def atBase (y : Y) := P.panel (P.C.first y)

def lift (y : Y) : (P.atBase y).K := ⟨y,P.subset _ rfl⟩

def frame : Angle (i := i) gx by' := by
  letI := by'.charted
  letI := bx.charted
  letI := bx.real ∞
  exact AngularFrame.joint P.C (fun y => F.V (P.B y).a)

def param (s : ℝ) (p : Y × ℝ) : X :=
  (P.atBase p.1).D.f (P.lift p.1,s • dir p.2)

theorem param_eq (s : ℝ) :
    P.param s = sphere gx by' P.frame s := by
  funext p
  unfold param
  rw [(P.atBase p.1).onPanel.points]
  rfl

theorem bound_le :
    P.radius ≤ bound hi gx by' := by
  let y := Classical.arbitrary Y
  exact (P.le (P.C.first y)).trans ((P.atBase y).onPanel.le.trans F.le)

theorem param_bij (hs : 0 < s) (hr : s < P.radius) :
    BijOn (P.param s) (univ ×ˢ Ico (0:ℝ) (2*Real.pi))
      {x | SerreRestriction.radius hi gx by' x = s} := by
  rw [P.param_eq,← outerBoundary hi gx by' F.U F.neighborhood hs (hr.trans_le P.bound_le)]
  exact sphere_bij hi gx by' F.U F.neighborhood hs (hr.trans_le P.bound_le) P.frame

theorem param_domain (hs : 0 ≤ s) (hr : s < P.radius) (p : Y × ℝ) :
    P.param s p ∈ domain (P.atBase p.1).Q (P.atBase p.1).j ∧
      (P.atBase p.1).Q.gradient (P.param s p) (P.atBase p.1).Q.w ≠ 0 := by
  have h : (P.lift p.1,s • dir p.2) ∈ cylinder (P.atBase p.1).K (P.atBase p.1).r :=
    ⟨trivial,mem_ball_zero_iff.mpr ((angular_norm hs _).trans_lt
      (hr.trans_le (P.le (P.C.first p.1))))⟩
  exact ⟨(P.atBase p.1).D.hm h,(P.atBase p.1).D.ht _ h⟩

/-- Evaluate with the smooth local parametrization at the selected angle.
No derivative of the measurable selector is taken. -/
theorem frame_at (hs : 0 ≤ s) (hr : s < P.radius) (y : Y) (t : ℝ) :
    letI := bx.charted
    let B := P.atBase y
    let e := by'.coord (F.point B.a)
    let Φ := Polar.angles (q+1)
    let p := (P.lift y,s • dir t)
    ∃ L : Model (2*(q+1)) →ₗ[ℝ] Model (2*(q+1)),
      L.det = (HodgeVolume.factor gy e (e y))⁻¹ ∧
      ∀ l, Matrix.vecCons (s • B.D.vertical p (Complex.I * dir t)) (B.D.h p) l = fderiv ℝ
        ((centers bx).chart B.j ∘ sphere gx by' (F.V B.a) s ∘ chart e Φ)
        (coords e Φ (y,t)) (L (Pi.basisFun ℝ _ l)) :=
  (P.atBase y).onPanel.evaluates hs (hr.trans_le (P.le _)) (P.lift y) t

end Panels
end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.NormalCover.Panels.param_eq
#print axioms KT3.SerreRestriction.NormalCover.Panels.param_bij
#print axioms KT3.SerreRestriction.NormalCover.Panels.param_domain
#print axioms KT3.SerreRestriction.NormalCover.Panels.frame_at
