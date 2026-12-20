import PanelTubeData
import ProjectionMixed
import RegularizedCutoff
import PolePrimitive

/-! # A Laurent cover at one fixed positive inner radius -/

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
set_option maxHeartbeats 2500000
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


open LaurentFamily.Transverse
variable [SecondCountableTopology X] [T2Space Y]

variable {t : ℝ} (ht : 0 < t) (hr : t < P.radius)
    (v : Space gy) (a : PoleForm hi bx by')

abbrev Sheet (hi : ClosedEmbedding.Presentation i) (gx : Fundamental.Metric bx)
    (gy : Fundamental.Metric by') (v : Space gy) :=
  PoleChart.Pieces bx (Projected.connection hi gx gy v) (Set.range (i.val.base : Y → X))

/-- Each member is read in an adapted frame of the given pole form.
The scalar multiplier is common to all charts on the punctured tube. -/
structure Input where
  m : X → ℂ
  I : Type 1
  L : I → Sheet hi gx gy v
  cover : letI := bx.charted; letI := bx.real ∞
          ∀ x ∈ (P.innerTube ht hr).Ω, ∃ r, (L r).B.At x
  read : ∀ r, PoleChart.Reads (L r) a m

variable {P ht hr v a}

def Input.atlas (D : P.Input ht hr v a) :
    LaurentCover (P.innerTube ht hr) (Projected.connection hi gx gy v)
      (Set.range (i.val.base : Y → X)) := by
  let := bx.charted
  let := bx.real ∞
  exact ⟨D.I,D.L,D.cover,fun r k => (D.read r).agrees (D.read k)⟩

omit [SecondCountableTopology X] [T2Space Y] in
theorem no_pole_on_boundary (P : Panels F gy) (ht : 0 < t) (hr : t < P.radius) :
    ∀ x ∈ (P.innerTube ht hr).D.boundary, x ∉ Set.range (i.val.base : Y → X) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  have e : (P.innerTube ht hr).D.boundary = {x : X | (metricTube hi gx by').radius x = t} :=
    innerBoundary hi gx by' P.patchU P.patchU_mem ht (hr.trans_le P.bound_le)
  rw [e]
  rintro _ hx ⟨y,rfl⟩
  let D := metricTube hi gx by'
  change D.radius (i.val.base y) = t at hx
  rw [D.radius_image] at hx
  exact ht.ne hx

theorem Input.tests (D : P.Input ht hr v a) :
    ∃ A B, D.atlas.Reads A B := by
  let F' := P.innerTube ht hr
  let : CompactSpace F'.M := (inferInstance : CompactSpace X)
  exact D.atlas.realize (P.no_pole_on_boundary ht hr)

end Panels
end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.NormalCover.Panels.Input.atlas
#print axioms KT3.SerreRestriction.NormalCover.Panels.no_pole_on_boundary
#print axioms KT3.SerreRestriction.NormalCover.Panels.Input.tests
