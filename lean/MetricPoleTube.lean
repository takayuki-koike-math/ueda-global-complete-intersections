import MetricInnerMatch
import ParallelPatch

/-! # The parallel tube with its prescribed meromorphic boundary value -/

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
    (D : CartesianData hi gx by' U hU hp hr gy P)
    {c : X → (outerDomain hi gx by' U hU hp hr).C.Index}
    {z : X → H (q+1+1)} {v : X → Fin (2*(q+1)+1+1) → H (q+1+1)}
    {h : BulkData gx _ (outerDomain hi gx by' U hU hp hr) c z v}
    (B : SpherePatch (D.exterior c z v h))

open MeasureTheory
variable [SecondCountableTopology Y] {pair : ℂ}
    (he : let _ := borel Y
          (∫ y, P.theta y ∂Serre.Excision.volume gy) = pair)
    {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    {b : ℕ → G} (S : FixedTube G b)
    (hF : S.F = innerDomain hi gx by' U hU hp hr)
    (w : G)

/-- The regularization patches do not involve the limiting test. -/
def _root_.KT3.ParallelTube.withXi {F : TubeAmbient} (T : ParallelTube G b)
    (e : T.F = F) (ξ : TubeTest F.C F.K F.n) : ParallelTube G b :=
  { T with ξ := e.symm ▸ ξ }

namespace CartesianData

theorem innerMatch_boundary (hc : B.Compatible)
    (hξ : ∀ x : X, radius hi gx by' x = t →
        (scalarForm (D.exterior c z v h).measured.F.C (S.readXi hF).val) x =
        (scalarForm (D.exterior c z v h).measured.F.C ((D.exterior c z v h).extension a).val) x)
    (hu : D.TestFirst a B S hF w) :
    InnerMatch S w ((D.interior he).face S hF) := by
  let R := D.exterior c z v h
  refine (D.interior he).match_of_chart S hF (2*q+1) rfl (B.gamma a) ?_ hu
  intro y l
  have hb : (R.measured.F.C.chart (R.j y l)).symm (R.measured.y y l) ∈
      {x | radius hi gx by' x = t} := by
    rw [R.sphere_point]
    let := by'.charted
    let := bx.charted
    let := bx.real ∞
    exact R.V.radius (metricTube hi gx by') hp.le hr.le (y,l)
  refine Eq.trans ?_ (B.onInner a y l hc (R.extendsPole a))
  exact congrArg (fun f : Form R.measured.F.E (2*(q+1)) => f.compContinuousLinearMap
    (inverseTangent (R.measured.F.C.chart (R.j y l)) (R.measured.y y l))) (hξ _ hb)

/-- The same ambient manifold, covariant one-form, and regularized sections
can be used with the meromorphic extension as the limiting test. -/
theorem parallel_innerMatch (T : ParallelTube G b)
    (e : T.F = innerDomain hi gx by' U hU hp hr)
    (hc : B.Compatible)
    (hu : D.TestFirst a B T.toRegularized.toChart.toFixed e w) :
    let T' := T.withXi e ((D.exterior c z v h).extension a)
    let S' := T'.toRegularized.toChart.toFixed
    InnerMatch S' w ((D.interior he).face S' e) :=
  D.innerMatch_extension a B he T.toRegularized.toChart.toFixed e w hc hu

end CartesianData
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.CartesianData.innerMatch_boundary
#print axioms KT3.SerreRestriction.CartesianData.parallel_innerMatch
