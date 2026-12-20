import MetricExponential

/-! # From Cartesian normal charts to the two inputs of the metric estimate -/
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
variable (by' : A.Pure (q+1)) (U : Y → Set Y) (hU : ∀ y, U y ∈ 𝓝 y)
    {t : ℝ} (hp : 0 < t) (hr : t < bound hi gx by')


variable (gy : Fundamental.Metric by') {P : Normal.Patch Y (q+1)}

structure CartesianData (P : Normal.Patch Y (q+1)) where
  V : Angle (i := i) gx by'
  j : Y → ℝ → (outerDomain hi gx by' U hU hp hr).C.Index
  T : ∀ x l, Normal.Trace P (H (q+1+1)) t x l
  charts :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    letI := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    (∀ p, sphere (i := i) gx by' V t p ∈ ((centers bx).chart (j p.1 p.2)).source) ∧
    ∀ y, Nonempty (AngularFrame.CartesianPatch gy (centers bx) (fun p => j p.1 p.2)
      (fun p => Matrix.vecCons (t • (T p.1 p.2).a) (T p.1 p.2).h)
      bx.positiveAtlas V t (U y))

variable {hi gx by' U hU hp hr gy}
    (D : CartesianData hi gx by' U hU hp hr gy P)

theorem CartesianData.base : BaseReadings hi gx by' U hU hp hr gy D.V
    (fun p => D.j p.1 p.2)
    (fun p => Matrix.vecCons (t • (D.T p.1 p.2).a) (D.T p.1 p.2).h) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨h,hc⟩ := D.charts
  exact ⟨h,fun y => ⟨(Classical.choice (hc y)).toBase hp⟩⟩

variable [T2Space Y]

def CartesianData.exterior
    (a : X → (outerDomain hi gx by' U hU hp hr).C.Index)
    (z : X → H (q+1+1)) (v : X → Fin (2*(q+1)+1+1) → H (q+1+1))
    (h : BulkData gx _ (outerDomain hi gx by' U hU hp hr) a z v) :
    MetricRead hi gx gy U hU hp hr P where
  V := D.V
  index := a
  z := z
  v := v
  bulk := h
  j := D.j
  T := D.T
  panels := (D.base.both hi gx by' U hU hp hr gy D.V _ _).1

open MeasureTheory
variable [SecondCountableTopology Y]

def model {z : ℂ} (gy : Fundamental.Metric by') (P : Normal.Patch Y (q+1))
    (he : let _ := borel Y
          (∫ y, P.theta y ∂Serre.Excision.volume gy) = z) : PolarModel z := by
  let _ := borel Y
  let _ : BorelSpace Y := ⟨rfl⟩
  exact { X := Y, μ := HodgeVolume.dV gy, dim := q+1, P := P, representative := he }

def CartesianData.interior {z : ℂ}
    (he : let _ := borel Y
          (∫ y, P.theta y ∂Serre.Excision.volume gy) = z) :
    InnerPanel (innerDomain hi gx by' U hU hp hr)
      (model gy P he) (sphere gx by' D.V t) t where
  compact := inferInstanceAs (CompactSpace X)
  borel := ⟨rfl⟩
  A := A
  a := by'
  g := gy
  volume := rfl
  e := rfl
  j := D.j
  T := D.T
  localData := (D.base.both hi gx by' U hU hp hr gy D.V _ _).2

end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.CartesianData.exterior
#print axioms KT3.SerreRestriction.CartesianData.interior
