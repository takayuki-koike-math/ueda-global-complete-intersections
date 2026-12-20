import HorizontalField
import PolarVolumeFrame
import CircleDerivative
import NormalCocycle
import MovingIntegral

/-! # The actual frame on an oriented panel, normalized for the base volume -/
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
variable {hi gx} (F : NormalCover hi gx by') (k : Fin F.count)
    (Q : ResidueStalks.Patch i bx by') (j : letI := bx.charted; (centers bx).Index)
    {Z : Type} [TopologicalSpace Z] (c : Z → Y) {R : ℝ}


open scoped ComplexConjugate


open KT3.SerreTube.Face ANNS.ChapterIII
variable (gy : Fundamental.Metric by') {s : ℝ}

/-- A compact piece in one normal panel and one integration chart. -/
structure OnPanel (D : MovingChart.Field Q j Z R) : Prop where
  le : R ≤ F.r
  mem : ∀ x, c x ∈ F.S k
  points : D.f = F.pointAt k c
  vertical : D.vertical = F.vertical k j c
  horizontal : D.h = F.horizontal k j c (F.basis gy k ∘ c)

theorem normalized_field [CompactSpace Z] (hc : Continuous c)
    (hk : ∀ x, c x ∈ F.S k) (hm : ∀ x, i.val.base (c x) ∈ domain Q j) :
    ∃ R : ℝ, 0 < R ∧ ∃ D : MovingChart.Field Q j Z R, F.OnPanel k Q j c gy D := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  have hb := (F.basis_continuousOn gy k).comp_continuous hc fun x => (F.oriented k).sub (hk x)
  obtain ⟨r,hr,hl,D,hf,hv,hh⟩ :=
    F.realize_horizontal k Q j c (F.basis gy k ∘ c) hc hk hm hb
  exact ⟨r,hr,D,hl,hk,hf,hv,hh⟩

namespace OnPanel
variable {F k Q j c gy} {D : MovingChart.Field Q j Z R} (B : F.OnPanel k Q j c gy D)
include B

theorem evaluates (hs : 0 ≤ s) (hr : s < R) (x : Z) (t : ℝ) :
    letI := bx.charted
    let e := by'.coord (F.point k)
    let Φ := Polar.angles (q+1)
    let p := (x,s • dir t)
    ∃ L : Model (2*(q+1)) →ₗ[ℝ] Model (2*(q+1)),
      L.det = (HodgeVolume.factor gy e (e (c x)))⁻¹ ∧
      ∀ l, Matrix.vecCons (s • D.vertical p (Complex.I * dir t)) (D.h p) l = fderiv ℝ
        ((centers bx).chart j ∘ sphere gx by' (F.V k) s ∘ chart e Φ)
        (coords e Φ (c x,t)) (L (Pi.basisFun ℝ _ l)) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  intro e Φ p
  have hn : ‖s • dir t‖ < R := (angular_norm hs t).trans_lt hr
  have hz := hn.trans_le B.le
  have hm : F.pointAt k c p ∈ ((centers bx).chart j).source := by
    rw [← B.points]
    exact (D.hm (show p ∈ cylinder Z R from ⟨trivial,mem_ball_zero_iff.mpr hn⟩)).1
  have hd := (F.chartMap_smooth k j (c x) (s • dir t) (B.mem x) hz hm).differentiableAt (by simp)
  obtain ⟨L,hdet,hbasis⟩ := F.basis_det gy k (c x)
  refine ⟨L,hdet,?_⟩
  intro l
  change _ = fderiv ℝ (F.chartMap k j ∘ circleLift s ∘ Polar.angles (q+1))
    ((Polar.angles (q+1)).symm (e (c x),t)) (L (Pi.basisFun ℝ _ l))
  rw [circle_derivative _ _ _ hd,hbasis]
  cases l using Fin.cases with
  | zero =>
    simp only [Matrix.cons_val_zero,one_smul]
    rw [B.vertical,← map_smul]
    exact F.vertical_eq_chartMap k j c x (s • dir t) _ (B.mem x) hz hm
  | succ l =>
    simp only [Matrix.cons_val_succ,zero_smul]
    rw [B.horizontal]
    rfl

end OnPanel
end NormalCover
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.NormalCover.normalized_field
#print axioms KT3.SerreRestriction.NormalCover.OnPanel.evaluates
