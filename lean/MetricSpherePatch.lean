import MetricPole

/-! # The boundary values in a fixed chart for each normal disk -/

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

variable {X Y : TopCat.{0}} [SecondCountableTopology X]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open LaurentFamily
variable (gy : Fundamental.Metric by') (u : HolOne bx) (a : PoleForm hi bx by')
    {P : Normal.Patch Y (q+1)} {t : ℝ}
    (U : Y → Set Y) (hU : ∀ y, U y ∈ 𝓝 y) (hp : 0 < t) (hr : t < bound hi gx by')


open ANNS.ChartTangentMaps

open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

variable {hi gx gy U hU hp hr}
    (R : MetricRead hi gx gy U hU hp hr P)

/-- The residue patch over a base point is used at every angle in its fiber. -/
structure SpherePatch where
  Q : Y → ResidueStalks.Patch i bx by'
  mem : ∀ y l, sphere gx by' R.V t (y,l) ∈ (Q y).U
  transverse : ∀ y l, (Q y).gradient (sphere gx by' R.V t (y,l)) (Q y).w ≠ 0

namespace SpherePatch
variable {R} (B : SpherePatch R) (y : Y) (l : ℝ)

def L := R.shift y l (B.Q y) (B.mem y l)

def Compatible : Prop :=
  (∀ y l, P.w y (t • Normal.dir l) =
    Atlas.extend (eqn (B.Q y).a) (sphere gx by' R.V t (y,l))) ∧
  (∀ y l, (R.T y l).dw =
    (B.Q y).differential (sphere gx by' R.V t (y,l)) (B.L y l))

def gamma (a : PoleForm hi bx by') (y : Y) (l : ℝ) :=
  (B.Q y).divided hi (sphere gx by' R.V t (y,l)) (B.L y l) a

def beta (u : HolOne bx) (y : Y) (l : ℝ) :=
  (B.Q y).ambientAnti (sphere gx by' R.V t (y,l)) (B.L y l) u

omit [T2Space Y] in
theorem onFace (hc : B.Compatible)
    (hu : (R.T y l).u = wedge (B.gamma a y l) (B.beta u y l)) :
    ∃ K : MeasuredRead hi gx gy R.measured.charts (R.j y l) (R.measured.y y l),
      K.read.OnFace u a := by
  let K := R.patchFaceRead y l (B.Q y) (B.mem y l) (B.transverse y l)
  refine ⟨K.measured,K.onFace u a ?_ ?_ ?_⟩
  · exact (hc.1 y l).trans (congrArg (Atlas.extend (eqn (B.Q y).a)) (R.sphere_point y l).symm)
  · exact (hc.2 y l).trans (congrArg (fun x => (B.Q y).differential x (B.L y l))
      (R.sphere_point y l).symm)
  · exact hu.trans (congrArg (fun x =>
      wedge ((B.Q y).divided hi x (B.L y l) a) ((B.Q y).ambientAnti x (B.L y l) u))
      (R.sphere_point y l).symm)

omit [T2Space Y] in
theorem onInner (hc : B.Compatible)
    {ξ : TubeTest R.measured.F.C R.measured.F.K (2*(q+1))} (hξ : R.ExtendsPole a ξ) :
    coordinate (R.measured.F.C.chart (R.j y l)) (scalarForm R.measured.F.C ξ.val)
      (R.measured.y y l) =
      (P.w y (t • Normal.dir l))⁻¹ • left (R.T y l).dw (B.gamma a y l) := by
  rw [hc.1,hc.2]
  exact R.pole_on_sphere y l (B.Q y) (B.mem y l) (B.transverse y l) hξ

end SpherePatch
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.SpherePatch.onFace
#print axioms KT3.SerreRestriction.SpherePatch.onInner
