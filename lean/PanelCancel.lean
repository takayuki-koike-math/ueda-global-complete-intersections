import PanelCurrents

/-! # Cancellation of the two boundary currents on a common test -/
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


open ANNS.ManifoldSimplexCurrents ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite
variable (hs : 0 < s) (hr : s < P.radius)

theorem signed_opposite {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (f : E [⋀^Fin (n+1)]→L[ℝ] ℂ) (v : Fin (n+1) → E) :
    f (Face.orient .outside v) = -f (Face.orient .inside v) := by
  have hv : Face.orient .outside v = Function.update v 0 (-v 0) := by
    ext k
    cases k using Fin.cases <;> simp [Face.orient,Face.Side.out]
  rw [hv,Face.orient_inside]
  have h := f.map_update_neg v (0 : Fin (n+1)) (v 0)
  rw [show Function.update v 0 (v 0) = v by simp] at h
  exact h

theorem cancel (f : TubeTest (P.outerTube hs hr).C (P.outerTube hs hr).K (2*(q+1)+1)) :
    let D := P.outerTube hs hr
    let B := P.innerTube hs hr
    D.D.boundaryCurrent D.C D.K f + B.D.boundaryCurrent B.C B.K f = 0 := by
  let := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  intro D B
  apply eq_neg_iff_add_eq_zero.mp
  refine (P.outer_current_prod hs hr f).trans ?_
  refine Eq.trans ?_ (congrArg Neg.neg (P.inner_current_prod hs hr f).symm)
  rw [← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun p =>
    signed_opposite (coordinate (D.C.chart (P.faceIndex p)) (scalarForm D.C f.val)
      (D.C.chart (P.faceIndex p) (P.param s p))) (P.unsigned s p))

theorem stokes_cancel (f : TubeTest (P.outerTube hs hr).C (P.outerTube hs hr).K (2*(q+1)+1)) :
    let D := P.outerTube hs hr
    let B := P.innerTube hs hr
    D.D.current D.C D.K (testDCLM D.C D.K f) + B.D.current B.C B.K (testDCLM B.C B.K f) = 0 := by
  intro D B
  exact (congrArg₂ (· + ·) (D.D.stokes D.C D.K f) (B.D.stokes B.C B.K f)).trans (P.cancel hs hr f)

end Panels
end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.NormalCover.Panels.signed_opposite
#print axioms KT3.SerreRestriction.NormalCover.Panels.cancel
#print axioms KT3.SerreRestriction.NormalCover.Panels.stokes_cancel
