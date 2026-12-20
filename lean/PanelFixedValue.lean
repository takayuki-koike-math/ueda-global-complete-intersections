import PanelInnerTest
import PanelFaceCover
import InnerPanelMatch

/-! # Transporting the fixed-tube current to the metric tube

The only compatibility is equality of the ambient data. Smoothness of the
one-form follows from the fixed tube, and replacing ξ preserves that form.
-/
namespace KT3.FixedTube
open ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
open scoped ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] {b : ℕ → G}
    {D : TubeAmbient} (S : FixedTube G b) (h : S.F = D) (v : G)

theorem readAlpha_smooth (j : D.C.Index) :
    ContDiffOn ℝ ∞ (coordinate (D.C.chart j) (S.readAlpha h v)) (D.C.chart j).target := by
  subst D
  exact S.smooth v j

def readTest : SmoothForms (m := 1) D.C :=
  ofScalarSection D.C (S.readAlpha h v) (S.readAlpha_smooth h v)

theorem readTest_eq : scalarForm D.C (S.readTest h v) = S.readAlpha h v :=
  scalarForm_ofScalarSection D.C (S.readAlpha h v) (S.readAlpha_smooth h v)

theorem value_withXi (ξ : TubeTest D.C D.K D.n) :
    (S.withXi h ξ).value v = D.D.boundaryCurrent D.C D.K
      (wedgeOne D.C D.K (S.readAlpha h v) (S.readAlpha_smooth h v) ξ) := by
  subst D
  rfl

theorem value_withXi_of_read (ξ : TubeTest D.C D.K D.n)
    (η : Section (E := D.E) (M := D.M) 1)
    (hη : ∀ j, ContDiffOn ℝ ∞ (coordinate (D.C.chart j) η) (D.C.chart j).target)
    (he : η = S.readAlpha h v) :
    (S.withXi h ξ).value v = D.D.boundaryCurrent D.C D.K (wedgeOne D.C D.K η hη ξ) := by
  subst η
  exact S.value_withXi h v ξ

end
end KT3.FixedTube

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


open ANNS.ManifoldSimplexCurrents
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite



variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] {b : ℕ → G}
    (hs : 0 < s) (hr : s < P.radius) (S : FixedTube G b) (h : S.F = P.innerTube hs hr) (v : G)

def innerAlpha : Test bx := S.readTest h v

theorem innerAlpha_eq :
    letI := bx.charted
    letI := bx.real ∞
    scalarForm (centers bx) (P.innerAlpha hs hr S h v) = S.readAlpha h v :=
  S.readTest_eq h v

variable [SecondCountableTopology X] (a : PoleForm hi bx by')

theorem value_inner_of_read (α : Test bx)
    (he : letI := bx.charted
          letI := bx.real ∞
          scalarForm (centers bx) α = S.readAlpha h v) :
    let D := P.innerTube hs hr
    (S.withXi h (PoleChart.extension hi gx a hs)).value v =
      D.D.boundaryCurrent D.C D.K (innerTest gx α a hs) := by
  let := bx.charted
  let := bx.real ∞
  exact S.value_withXi_of_read h v (PoleChart.extension hi gx a hs)
    (scalarForm (centers bx) α)
    (ANNS.ManifoldExteriorDerivative.coordinate_smooth (centers bx) α) he

theorem value_inner :
    let D := P.innerTube hs hr
    (S.withXi h (PoleChart.extension hi gx a hs)).value v =
      D.D.boundaryCurrent D.C D.K (innerTest gx (P.innerAlpha hs hr S h v) a hs) :=
  P.value_inner_of_read hs hr S h v a _ (P.innerAlpha_eq hs hr S h v)

theorem exists_innerAlpha :
    letI := bx.charted
    letI := bx.real ∞
    let D := P.innerTube hs hr
    ∃ α : Test bx, scalarForm (centers bx) α = S.readAlpha h v ∧
      (S.withXi h (PoleChart.extension hi gx a hs)).value v =
        D.D.boundaryCurrent D.C D.K (innerTest gx α a hs) :=
  ⟨P.innerAlpha hs hr S h v,P.innerAlpha_eq hs hr S h v,P.value_inner hs hr S h v a⟩

end Panels
end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.NormalCover.Panels.innerAlpha
#print axioms KT3.SerreRestriction.NormalCover.Panels.innerAlpha_eq
#print axioms KT3.SerreRestriction.NormalCover.Panels.value_inner_of_read
#print axioms KT3.SerreRestriction.NormalCover.Panels.value_inner
#print axioms KT3.SerreRestriction.NormalCover.Panels.exists_innerAlpha
#print axioms KT3.FixedTube.readAlpha_smooth
#print axioms KT3.FixedTube.readTest
#print axioms KT3.FixedTube.readTest_eq
#print axioms KT3.FixedTube.value_withXi
#print axioms KT3.FixedTube.value_withXi_of_read
