import BulkOrientation
import PurePositiveAtlas
import LevelParam

/-! # Full-dimensional coordinate substitution on an oriented level patch -/
namespace KT3.SerreTube.Bulk
open ANNS ANNS.BoxFormStokes ANNS.EmbeddedBoundary
open Filter Topology MeasureTheory TopologicalSpace Set
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open scoped Manifold ContDiff ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 7700

variable {X : Type} [TopologicalSpace X] {d : ℕ}
    {A : ANNS.ChapterIII.ComplexGeometry.Atlas X} {b : A.Pure (d+1)}
    {u : X → ℝ} {p : X}

/-- On the footprint, the inverse holomorphic chart in paired coordinates
is precisely the inverse of the positive reference box. -/
theorem level_coord
    (B : letI := b.charted
         LevelChart b.positiveAtlas u p) :
    letI := b.charted
    let c := b.coord p
    let Φ := (Atlas.Pure.pairedCoords d).symm
    let f := B.patch.coord ∘ chart c Φ
    ∀ z ∈ footprint c Φ B.patch,
      ContDiffAt ℝ ∞ f z ∧ 0 < B.patch.sign * (fderiv ℝ f z).det := by
  let := b.charted
  intro c Φ f z hz
  obtain ⟨x,hx,he⟩ := hz
  let R := b.positiveAtlas.ref p
  have hz : R.e x = z := by
    change Φ.symm (c x) = z
    rw [he,Φ.symm_apply_apply]
  rw [← hz]
  have ha : x ∈ B.a.e.source := hx.2
  have hr : x ∈ R.e.source := B.sub ha
  exact ⟨(R.smooth B.a).contDiffAt ((R.e.symm.trans B.a.e).open_source.mem_nhds
    (R.src B.a hr ha)),B.jac_positive p ha hr⟩

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    (g : Fundamental.Metric b)
    (C : letI := b.charted
         SmoothBundle.AdaptedCenters (E := H (d+1)) (Fin 1 → ℂ) (Bundle.Trivial X (Fin 1 → ℂ)))
    (j : letI := b.charted
         X → C.Index)
    (y : X → H (d+1)) (v : X → Fin (2*d+1+1) → H (d+1))

def Transport.of_level (hu : Continuous u)
    (B : letI := b.charted
         LevelChart b.positiveAtlas u p)
    (hΦ : MeasurePreserving (Atlas.Pure.pairedCoords d).symm volume volume)
    (hf : letI := b.charted
          let c := b.coord p
          let Φ := (Atlas.Pure.pairedCoords d).symm
          let L := fderiv ℝ (B.patch.coord ∘ chart c Φ)
          ∀ᵐ x ∂HodgeVolume.dV g, x ∈ {x | 0 ≤ u x} ∩ B.patch.ambient →
            x ∈ (C.chart (j x)).source ∧ y x = C.chart (j x) x ∧
            ∀ k, v x k = fderiv ℝ (C.chart (j x) ∘ B.patch.param) (B.patch.coord x)
              (normalizedMap g c Φ L x (Pi.basisFun ℝ (Fin (2*d+1+1)) k))) :
    letI := b.charted
    letI := b.real ∞
    Transport C B.patch (HodgeVolume.dV g) j y v := by
  letI := b.charted
  letI := b.real ∞
  let c := b.coord p
  let Φ := (Atlas.Pure.pairedCoords d).symm
  let L := fderiv ℝ (B.patch.coord ∘ chart c Φ)
  have h := level_coord B
  exact Transport.of_chart g c Φ B.patch L C j y v (b.admitted p) hΦ
    (isClosed_le continuous_const hu) (fun _ hx => B.sub hx.2)
    (fun z hz => ((h z hz).1.continuousAt_fderiv (by simp)).continuousWithinAt)
    (fun z hz => ((h z hz).1.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => (h z hz).2) hf

end
end KT3.SerreTube.Bulk
#print axioms KT3.SerreTube.Bulk.level_coord
#print axioms KT3.SerreTube.Bulk.Transport.of_level
