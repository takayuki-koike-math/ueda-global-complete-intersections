import BulkOrientation
import PairedCartesian
import HermitianUnitFrame

/-! # The volume frame for a level chart

The paired real coordinates preserve Lebesgue measure. The transition
derivative from the normalized Hermitian frame to any integration chart
is the derivative computed through the local defining box.
-/
namespace KT3.SerreTube.Bulk
open ANNS ANNS.BoxFormStokes Filter Topology MeasureTheory TopologicalSpace Set
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open ANNS.EmbeddedBoundary (Box LevelChart)
open Atlas.Pure
open scoped Manifold ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 7800

theorem paired_preserving (d : ℕ) :
    MeasurePreserving (pairedCoords d).symm volume volume := by
  have h : (pairedCoords d).symm =
      (Polar.baseVolume (d+1) _ (pairedSize d).symm).val := by
    apply DFunLike.ext
    intro w
    exact (Polar.paired_join w).trans (Polar.baseVolume_apply (pairedSize d).symm w).symm
  rw [h]
  exact (Polar.baseVolume (d+1) _ (pairedSize d).symm).property

theorem first_apply (n : ℕ) (r : ℝ) (k : Fin (n+1)) :
    first n r (Pi.basisFun ℝ _ k) =
      (if k = 0 then r else 1) • Pi.single k (1 : ℝ) := by
  rw [first,Pi.basisFun_apply,Matrix.toLin'_apply,Matrix.mulVec_single_one]
  funext i
  by_cases he : i = k
  · subst i
    simp
  simp [he]

section BoxChange
variable {M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {n : ℕ} {x : M}

theorem box_chain (a b : Box E M n) (e : OpenPartialHomeomorph M E)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M)
    (ha : x ∈ a.e.source) (hb : x ∈ b.e.source) (hx : x ∈ e.source) :
    fderiv ℝ (e ∘ a.e.symm) (a.e x) =
      (fderiv ℝ (e ∘ b.e.symm) (b.e x)).comp (fderiv ℝ (a.coord b) (a.e x)) := by
  have hg : e ∘ a.e.symm =ᶠ[𝓝 (a.e x)] (e ∘ b.e.symm) ∘ (a.coord b) :=
    ((a.e.symm.trans b.e).open_source.eventually_mem (a.src b ha hb)).mono fun _ hz =>
      congrArg e (b.e.left_inv hz.2).symm
  have hm : a.coord b (a.e x) = b.e x := congrArg b.e (a.e.left_inv ha)
  have hs : ContDiffOn ℝ ∞ (e ∘ b.e.symm) (b.e.symm.trans e).source :=
    contMDiffOn_iff_contDiffOn.mp <| (contMDiffOn_of_mem_maximalAtlas he).comp
      (b.inv.mono (fun _ h => h.1)) (fun _ h => h.2)
  have ht : b.e x ∈ (b.e.symm.trans e).source :=
    ⟨b.e.map_source hb,show b.e.symm (b.e x) ∈ e.source from
      Set.mem_of_eq_of_mem (b.e.left_inv hb) hx⟩
  have hd : DifferentiableAt ℝ (e ∘ b.e.symm) (a.coord b (a.e x)) := by
    rw [hm]
    exact (hs.contDiffAt ((b.e.symm.trans e).open_source.mem_nhds ht)).differentiableAt (by simp)
  rw [hg.fderiv_eq, fderiv_comp _ hd (a.diff b ha hb), hm]
end BoxChange

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {d : ℕ} {b : A.Pure (d+1)}
    (g : Fundamental.Metric b) {u : X → ℝ} {p x : X}

theorem first_frame (p x : X) (k : Fin (2*d+1+1)) :
    HodgeVolume.unitFrame g p x k =
      (pairedCoords d).symm
        (first (2*d+1) (HodgeVolume.factor g (b.coord p) (b.coord p x))⁻¹
          (Pi.basisFun ℝ _ k)) := by
  rw [HodgeVolume.unitFrame_apply,first_apply,map_smul,pairedCoords_symm]
  have h : k.val = 0 ↔ k = 0 := Fin.val_eq_zero_iff
  rw [if_congr h rfl rfl]
  rfl

theorem level_frame (B : letI := b.charted; LevelChart b.positiveAtlas u p)
    (e : OpenPartialHomeomorph X (H (d+1)))
    (he : letI := b.charted; e ∈ IsManifold.maximalAtlas 𝓘(ℝ,H (d+1)) ∞ X)
    (hx : letI := b.charted; x ∈ B.patch.ambient) (hj : x ∈ e.source)
    (k : Fin (2*d+1+1)) :
    letI := b.charted
    let c := b.coord p
    let Φ := (pairedCoords d).symm
    let L := fderiv ℝ (B.patch.coord ∘ chart c Φ)
    (fderiv ℝ (e ∘ c.symm) (c x) ∘ HodgeVolume.unitFrame g p x) k =
      fderiv ℝ (e ∘ B.patch.param) (B.patch.coord x)
        (normalizedMap g c Φ L x (Pi.basisFun ℝ _ k)) := by
  let := b.charted
  let := b.real ∞
  let R := b.positiveAtlas.ref p
  let c := b.coord p
  let Φ := (pairedCoords d).symm
  have hr : x ∈ R.e.source := B.sub hx
  have hc : x ∈ c.source := hr
  have ht : c x ∈ (c.symm.trans e).source :=
    ⟨c.map_source hc,show c.symm (c x) ∈ e.source from Set.mem_of_eq_of_mem (c.left_inv hc) hj⟩
  have hd : DifferentiableAt ℝ (e ∘ c.symm) (Φ (R.e x)) := by
    rw [show Φ (R.e x) = c x from Φ.apply_symm_apply _]
    exact ((ANNS.SmoothChartLocalLp.transition_smooth c e
      (IsManifold.subset_maximalAtlas ((b.mem_atlas).mpr (b.admitted p))) he).contDiffAt
      ((c.symm.trans e).open_source.mem_nhds ht)).differentiableAt (by simp)
  have h := box_chain R B.a e he hr hx hj
  change fderiv ℝ ((e ∘ c.symm) ∘ Φ) (R.e x) = _ at h
  rw [fderiv_comp _ hd Φ.differentiableAt,show Φ (R.e x) = c x from Φ.apply_symm_apply _,
    Φ.fderiv] at h
  dsimp only [Function.comp_apply]
  rw [first_frame]
  exact DFunLike.congr_fun h _

end
end KT3.SerreTube.Bulk

#print axioms KT3.SerreTube.Bulk.paired_preserving
#print axioms KT3.SerreTube.Bulk.first_apply
#print axioms KT3.SerreTube.Bulk.box_chain
#print axioms KT3.SerreTube.Bulk.first_frame
#print axioms KT3.SerreTube.Bulk.level_frame
