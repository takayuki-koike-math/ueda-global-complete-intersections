import MetricSides
import MetricCenter
import FaceLocalApplications

/-! # The Serre comparison on the metric exterior -/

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


structure MetricRead (P : Normal.Patch Y (q+1)) where
  V : Angle (i := i) gx by'
  index : X → (outerDomain hi gx by' U hU hp hr).C.Index
  z : X → (outerDomain hi gx by' U hU hp hr).E
  v : X → Fin (2*(q+1)+1+1) → (outerDomain hi gx by' U hU hp hr).E
  bulk : BulkData gx _ (outerDomain hi gx by' U hU hp hr) index z v
  j : Y → ℝ → (outerDomain hi gx by' U hU hp hr).C.Index
  T : ∀ x l, Normal.Trace P (outerDomain hi gx by' U hU hp hr).E t x l
  panels :
    let _ := borel Y
    let _ : BorelSpace Y := ⟨rfl⟩
    Face.LocalAtlas gy (outerDomain hi gx by' U hU hp hr).C (sphere gx by' V t) .outside t
      (fun p => j p.1 p.2)
      (fun p => Matrix.vecCons (t • (T p.1 p.2).a) (T p.1 p.2).h) (outerDomain hi gx by' U hU hp hr).D

variable {hi gx gy U hU hp hr}
  (R : MetricRead hi gx gy U hU hp hr P)

def MetricRead.measured :
    Measured gx gy {x | 0 ≤ radius hi gx by' x - t} P t where
  F := (outerDomain hi gx by' U hU hp hr)
  a := R.index
  z := R.z
  v := R.v
  bulk := R.bulk
  j := R.j
  y := fun x l => (outerDomain hi gx by' U hU hp hr).C.chart (R.j x l) (sphere gx by' R.V t (x,l))
  T := R.T
  face := FaceData.ofLocal gy (outerDomain hi gx by' U hU hp hr) _ R.j R.T R.panels

omit [SecondCountableTopology X] [T2Space Y] in
theorem MetricRead.on_boundary (x : Y) (l : ℝ) :
    (R.measured.F.C.chart (R.j x l)).symm (R.measured.y x l) ∈
      {z | 0 ≤ radius hi gx by' z - t} := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let T := metricTube hi gx by'
  let _ := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  have he := ((outerDomain hi gx by' U hU hp hr).C.chart (R.j x l)).left_inv (Face.LocalAtlas.source R.panels (x,l))
  exact Set.mem_of_eq_of_mem he (sub_nonneg.mpr (R.V.radius T hp.le hr.le (x,l)).ge :
    sphere gx by' R.V t (x,l) ∈ {z | 0 ≤ radius hi gx by' z - t})

def MetricRead.readings : Prop :=
  (∀ x ∈ {z | 0 ≤ radius hi gx by' z - t},
    ∃ L : MeasuredRead hi gx gy R.measured.charts (R.index x) (R.z x),
      (R.measured.F.C.chart (R.index x)).symm (R.z x) = x ∧
      R.v x = (L.F.display L.L).normalized gx) ∧
  (∀ x l, ∃ L : MeasuredRead hi gx gy R.measured.charts (R.j x l) (R.measured.y x l),
    L.read.OnFace u a)

end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.MetricRead.measured
#print axioms KT3.SerreRestriction.MetricRead.on_boundary
