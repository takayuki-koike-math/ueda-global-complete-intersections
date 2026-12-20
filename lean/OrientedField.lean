import UniformOriented
import MovingDisk
import ExponentialField

/-! # Reading local pole data on a member of the finite oriented normal atlas -/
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

def pointAt (p : Z × ℂ) : X := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  exact (F.V k).exponentialMap (c p.1,p.2)

def vertical (p : Z × ℂ) : ℂ →L[ℝ] H (q+1+1) := by
  let := bx.charted
  exact fderiv ℝ (fun z => (centers bx).chart j (F.pointAt k c (p.1,z))) p.2

def slope (x : Z) (v : ℂ) : ℂ :=
  Q.gradient (F.pointAt k c (x,0))
    (linear Q j (F.pointAt k c (x,0)) (F.vertical k j c (x,0) v))

omit [TopologicalSpace Z] in
/-- Cauchy-Riemann on the normal plane suffices for the full leading term. -/
theorem slope_linear (x : Z)
    (hI : F.slope k Q j c x Complex.I = F.slope k Q j c x 1 * Complex.I) (z : ℂ) :
    F.slope k Q j c x z = F.slope k Q j c x 1 * z := by
  let w := F.pointAt k c (x,0)
  let l : ℂ →L[ℝ] ℂ := ((Q.gradient w).restrictScalars ℝ).comp
    ((linear Q j w).toContinuousLinearMap.comp (F.vertical k j c (x,0)))
  change l Complex.I = l 1 * Complex.I at hI
  change l z = l 1 * z
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    simp only [Complex.real_smul,mul_one,Complex.re_add_im]
  conv_lhs => rw [hz,map_add,map_smul,map_smul,hI]
  rw [Complex.real_smul,Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im z]
  ring

def field (hR : R ≤ F.r) (hc : Continuous c) (hk : ∀ x, c x ∈ F.S k)
    (hm : Set.MapsTo (F.pointAt k c) (cylinder Z R) (domain Q j))
    (ht : ∀ p ∈ cylinder Z R, Q.gradient (F.pointAt k c p) Q.w ≠ 0)
    (h : Z × ℂ → Fin (2*(q+1)) → H (q+1+1)) (ch : ContinuousOn h (cylinder Z R))
    (hn : ∀ x, F.slope k Q j c x 1 ≠ 0)
    (hI : ∀ x, F.slope k Q j c x Complex.I = F.slope k Q j c x 1 * Complex.I)
    (hy : ∀ x b, Q.gradient (F.pointAt k c (x,0))
      (linear Q j (F.pointAt k c (x,0)) (h (x,0) b)) = 0) : MovingChart.Field Q j Z R := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let := by'.real ∞
  let V := F.V k
  let d := (centers bx).chart j
  have hd := (centers bx).modelCover.chart_smooth j
  have hs := fun (x : Z) (z : ℂ) (hz : ‖z‖ < R) =>
    (F.oriented k).smooth (c x) (hk x) z (hz.trans_le hR)
  have hd' (x : Z) (z : ℂ) (hz : ‖z‖ < R) :
      V.exponentialMap (c x,z) ∈ d.source :=
    (hm (show (x,z) ∈ cylinder Z R from ⟨trivial,mem_ball_zero_iff.mpr hz⟩)).1
  exact {
    f := F.pointAt k c
    hf := fun p hp => ((hs p.1 p.2 (mem_ball_zero_iff.mp hp.2)).continuousAt.comp
      (f := fun w : Z × ℂ => (c w.1,w.2))
      ((hc.comp continuous_fst).prodMk continuous_snd).continuousAt).continuousWithinAt
    hm := hm
    ht := ht
    center := fun x => ⟨c x,(V.exponentialMap_zero (c x)).symm⟩
    away := fun x z hz hb => V.exponentialMap_avoid (metricTube hi gx by') (c x) z hz
      ((hb.le.trans hR).trans F.le)
    vertical := F.vertical k j c
    h := h
    dv := fun x z hz => V.field_hasFDerivAt d hd (c x) z (hs x z hz) (hd' x z hz)
    cv := V.field_continuousOn d hd c hc hs hd'
    ch := ch
    first := fun x => F.slope k Q j c x 1
    ne := hn
    normal := fun x => F.slope_linear k Q j c x (hI x)
    tangent := hy }

end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.slope_linear
#print axioms KT3.SerreRestriction.NormalCover.field
