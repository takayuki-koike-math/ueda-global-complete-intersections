import MetricSpherePatch
import InnerPanelMatch
import MetricPanels

/-! # A pole on the metric tube gives the positive boundary test -/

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

namespace CartesianData

/-- The one-form is multiplied on the left for the interior computation. -/
def TestFirst : Prop :=
  ∀ y l, left
    (coordinate ((innerDomain hi gx by' U hU hp hr).C.chart (D.j y l)) (S.readAlpha hF w)
      ((innerDomain hi gx by' U hU hp hr).C.chart (D.j y l) (sphere gx by' D.V t (y,l))))
    (B.gamma a y l) = (D.T y l).u

theorem innerMatch
    (hc : B.Compatible)
    (hξ : (D.exterior c z v h).ExtendsPole a (S.readXi hF))
    (hu : D.TestFirst a B S hF w) :
    InnerMatch S w ((D.interior he).face S hF) := by
  refine (D.interior he).match_of_chart S hF (2*q+1) rfl (B.gamma a) ?_ ?_
  · intro y l
    exact B.onInner a y l hc hξ
  · exact hu

theorem innerMatch_extension (hc : B.Compatible)
    (hu : D.TestFirst a B S hF w) :
    let T := S.withXi hF ((D.exterior c z v h).extension a)
    InnerMatch T w ((D.interior he).face T hF) := by
  let ξ := (D.exterior c z v h).extension a
  let T := S.withXi hF ξ
  refine D.innerMatch a B he T hF w hc ?_ ?_
  · change (D.exterior c z v h).ExtendsPole a ((S.withXi hF ξ).readXi hF)
    rw [FixedTube.readXi_withXi]
    exact (D.exterior c z v h).extendsPole a
  · unfold T TestFirst
    rw [FixedTube.readAlpha_withXi]
    exact hu

end CartesianData
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.CartesianData.innerMatch
#print axioms KT3.SerreRestriction.CartesianData.innerMatch_extension
