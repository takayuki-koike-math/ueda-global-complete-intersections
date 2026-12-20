import CoverSpin

/-! # Construction of Cartesian boundary panels with a common angular gauge

The differential in the input is computed in a single smooth local frame.
The finite measurable choice is used only for the angle at which to read
the target basis. It is never differentiated.
-/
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
variable (by' : A.Pure (q+1))
open ANNS.BoxFormStokes

namespace NormalCover
variable {hi gx by'} (F : NormalCover hi gx by')


open KT3.SerreTube.Face ANNS.ChapterIII
variable {P : Normal.Patch Y (q+1)} {t : ℝ}

abbrev chartIndex (bx : AX.Pure (q+1+1)) :=
  letI := bx.charted
  (centers bx).Index

def centerIndex (t : ℝ) (p : Y × ℝ) : chartIndex bx := by
  letI := bx.charted
  letI := bx.real ∞
  exact Classical.choose ((centers bx).modelCover.covers (sphere gx by' F.frame t p))

theorem centerIndex_source (t : ℝ) (p : Y × ℝ) :
    letI := bx.charted
    sphere gx by' F.frame t p ∈ ((centers bx).chart (F.centerIndex t p)).source := by
  let := bx.charted
  let := bx.real ∞
  exact Classical.choose_spec ((centers bx).modelCover.covers (sphere gx by' F.frame t p))

def angular (a : Fin F.count) (p : Y × ℝ) : Y × ℝ :=
  FiberRotation.rotate (-AngularFrame.argument (F.unit a)) p

def Evaluates (gy : Fundamental.Metric by') (j : Y × ℝ → chartIndex bx)
    (T : ∀ x l, Normal.Trace P (H (q+1+1)) t x l) : Prop :=
  letI := bx.charted
  ∀ a, ∀ p : Y × ℝ, p.1 ∈ F.S a → p.2 ∈ period →
    let q' := F.angular a p
    let c := by'.coord (F.point a)
    let Φ := Polar.angles (q+1)
    ∃ L : Model (2*(q+1)) →ₗ[ℝ] Model (2*(q+1)),
      L.det = (HodgeVolume.factor gy c (c p.1))⁻¹ ∧
      ∀ k, Matrix.vecCons (t • (T q'.1 q'.2).a) (T q'.1 q'.2).h k = fderiv ℝ
        ((centers bx).chart (j q') ∘ sphere gx by' (F.V a) t ∘ chart c Φ)
        (coords c Φ p) (L (Pi.basisFun ℝ _ k))

theorem circle_read (h : F.Rotations) (a : Fin F.count)
    {p : Y × ℝ} (hy : p.1 ∈ F.S a) (t : ℝ) :
    let c := by'.coord (F.point a)
    let Φ := Polar.angles (q+1)
    sphere gx by' (F.adjusted a) t ∘ chart c Φ =ᶠ[𝓝 (coords c Φ p)]
      sphere gx by' (F.V a) t ∘ chart c Φ := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  intro c Φ
  have hm : p.1 ∈ c.source := (F.oriented a).sub hy
  have ht : (Φ (coords c Φ p)).1 ∈ c.target := by
    rw [coords,ContinuousLinearEquiv.apply_symm_apply]
    exact c.map_source hm
  have hc := chart_cont (c := c) (Φ := Φ) (z := coords c Φ p) ht
  have hu : (chart c Φ (coords c Φ p)).1 ∈ F.S a := by rw [chart_coords hm]; exact hy
  filter_upwards [hc.fst.preimage_mem_nhds ((F.selection.opened a).mem_nhds hu)] with w hw
  exact congrArg (onNormal (Y := Y) (M := X) gx.nativeMetric (H (q+1)) (i.val.base : Y → X))
    (F.adjusted_eq h a (chart c Φ w).1 hw (t • Normal.dir (chart c Φ w).2))

variable (gy : Fundamental.Metric by') (ht : 0 < t) (hr : t < F.r)
    (T : ∀ x l, Normal.Trace P (H (q+1+1)) t x l)

def cartesianDataOfIndex (h : F.Rotations) (j : Y × ℝ → chartIndex bx)
    (hj : letI := bx.charted
          ∀ p, sphere gx by' F.frame t p ∈ ((centers bx).chart (j p)).source)
    (he : F.Evaluates gy j T) :
    CartesianData hi gx by' F.U F.neighborhood ht (hr.trans_le F.le) gy P where
  V := F.frame
  j y l := j (y,l)
  T := T
  charts := by
    let := by'.charted
    let := bx.charted
    let := bx.real ∞
    let := borel Y
    let : BorelSpace Y := ⟨rfl⟩
    refine ⟨hj,?_⟩
    intro y
    let a := F.selection.index y
    have D := F.adjusted_oriented h a
    refine ⟨⟨F.unit a,F.unit_norm a,F.unit_measurable a,by'.coord (F.point a),
      by'.admitted (F.point a),Polar.angles (q+1),Polar.angles_volume (q+1),D.sub,
      fun y hy l => D.regular y hy _,D.reference ht hr,?_⟩⟩
    intro p hy hl q'
    obtain ⟨L,hL,hl'⟩ := he a p hy hl
    refine ⟨L,hL,?_⟩
    have hh := (F.circle_read h a (p := p) hy t).fun_comp ((centers bx).chart (j q'))
    exact fun k => (hl' k).trans
      (DFunLike.congr_fun (hh.fderiv_eq (𝕜 := ℝ)).symm (L (Pi.basisFun ℝ _ k)))

def cartesianData (h : F.Rotations) (he : F.Evaluates gy (F.centerIndex t) T) :
    CartesianData hi gx by' F.U F.neighborhood ht (hr.trans_le F.le) gy P :=
  F.cartesianDataOfIndex gy ht hr T h (F.centerIndex t) (F.centerIndex_source t) he

end NormalCover
end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.circle_read
#print axioms KT3.SerreRestriction.NormalCover.cartesianDataOfIndex
#print axioms KT3.SerreRestriction.NormalCover.cartesianData
