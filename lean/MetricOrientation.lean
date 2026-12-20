import DiskOriented
import MetricExponential

/-! # Positive normal panels for the chosen Hermitian metric -/
namespace ANNS.NormalTube
open Bundle NormalGeometry Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold
open ANNS.BoxFormStokes ANNS.EmbeddedBoundary ANNS.ChapterIII.ComplexTangent
open KT3.SerreTube.Face
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
set_option maxRecDepth 7800
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 65536

variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y M : Type} [TopologicalSpace Y] [ChartedSpace (H d) Y]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {g : NativeMetric E M} {i : Y → M} [FiniteDimensional ℝ E]
    (V : AngularFrame g (H d) i) (A : PositiveAtlas E M (2*d+1)) (p : Y)

namespace AngularFrame


namespace Oriented
variable {V A p} {U : Set Y} {r t : ℝ} (D : V.Oriented A p U r)

include D in
theorem at_angle (ht : 0 < t) (hr : t < r)
    (z : Model (2*d)) (hz : z ∈ strip (chartAt (H d) p) period (Polar.angles d))
    (hy : (chart (chartAt (H d) p) (Polar.angles d) z).1 ∈ U) :
    let x := KT3.SerreTube.Face.insert t z
    V.circle t (chart (chartAt (H d) p) (Polar.angles d) z) ∈ (A.ref (i p)).e.source ∧
      ContDiffAt ℝ 1 (V.cart A p) (Polar.polar x) ∧
      0 < (fderiv ℝ (V.cart A p) (Polar.polar x)).det := by
  intro x
  let w := Polar.polar x
  have ha : (Polar.cartesian d w).1 ∈ (chartAt (H d) p).target := by
    rw [show w = Polar.polar x from rfl,Polar.cartesian_polar]
    exact hz.1
  have he : Polar.decode p w =
      ((chart (chartAt (H d) p) (Polar.angles d) z).1,
      t • KT3.Normal.dir (Polar.angles d z).2) := by
    rw [Polar.decode,show w = Polar.polar x from rfl,Polar.cartesian_polar]
    rfl
  have h := D.positive (Polar.decode p w) (by rw [he]; exact hy)
    (by rw [he]; exact (KT3.Normal.angular_norm ht.le _).trans_lt hr)
  rw [Polar.encode_decode p ha] at h
  exact ⟨by rw [he] at h; exact h.1,h.2⟩

include D in
theorem reference (ht : 0 < t) (hr : t < r)
    (z : Model (2*d)) (hz : z ∈ strip (chartAt (H d) p) period (Polar.angles d))
    (hy : (chart (chartAt (H d) p) (Polar.angles d) z).1 ∈ U) :
    ∃ q : M, V.circle t (chart (chartAt (H d) p) (Polar.angles d) z) ∈ (A.ref q).e.source ∧
      ∃ f : Model (2*d+1) → Model (2*d+1),
        let x := KT3.SerreTube.Face.insert t z
        (A.ref q).e ∘ V.polar (chartAt (H d) p) (Polar.angles d) =ᶠ[𝓝 x] f ∘ Polar.polar ∧
        ContDiffAt ℝ 1 f (Polar.polar x) ∧ 0 < (fderiv ℝ f (Polar.polar x)).det := by
  have h := D.at_angle ht hr z hz hy
  exact ⟨i p,h.1,V.cart A p,Filter.EventuallyEq.of_eq (V.cart_polar A p),h.2⟩

include D in
theorem polar_positive (ht : 0 < t) (hr : t < r)
    (z : Model (2*d)) (hz : z ∈ strip (chartAt (H d) p) period (Polar.angles d))
    (hy : (chart (chartAt (H d) p) (Polar.angles d) z).1 ∈ U) :
    0 < (fderiv ℝ ((A.ref (i p)).e ∘ V.polar (chartAt (H d) p) (Polar.angles d))
      (KT3.SerreTube.Face.insert t z)).det := by
  have h := D.at_angle ht hr z hz hy
  rw [V.cart_polar]
  exact Polar.jac_comp_pos ht (h.2.1.differentiableAt one_ne_zero) h.2.2

end Oriented
end AngularFrame
end
end ANNS.NormalTube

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


theorem orientedCharts (p : Y) :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    ∃ (V : Angle (i := i) gx by') (S : Set Y) (r : ℝ),
      0 < r ∧ r ≤ bound hi gx by' ∧ V.Oriented bx.positiveAtlas p S r := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let := by'.real ∞
  let T := metricTube hi gx by'
  have hd : Module.finrank ℝ (H (q+1+1)) = Module.finrank ℝ (H (q+1)) + 2 := by
    rw [Atlas.Pure.paired_dim,Atlas.Pure.paired_dim]
    omega
  exact T.oriented_exponential bx.positiveAtlas p ((embedded hi).real by' bx) hd

end
end KT3.SerreRestriction

#print axioms ANNS.NormalTube.AngularFrame.Oriented.reference
#print axioms ANNS.NormalTube.AngularFrame.Oriented.polar_positive
#print axioms KT3.SerreRestriction.orientedCharts
