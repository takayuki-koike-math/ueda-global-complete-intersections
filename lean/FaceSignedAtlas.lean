import FaceSignedBasis
import FaceTransport

/-! # The signed boundary atlas from oriented polar charts

The inputs describe a single unsigned angular parametrization. Both sides
use the same normalized horizontal and angular vectors. ANNS chooses the
smooth splitting. Empty faces contribute zero without any local frame. -/
namespace KT3.SerreTube.Face
open Filter Topology MeasureTheory TopologicalSpace Set
open ANNS ANNS.BoxFormStokes ANNS.EmbeddedBoundary
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.ComplexGeometry
open scoped ENNReal Manifold ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 6900

def period := Ico (0:ℝ) (2*Real.pi)

variable {Y : Type} [TopologicalSpace Y] {X E : Type}
    [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    {Ω : Set X} {d n : ℕ} (P : Patch E Ω (n+1))
    {A : ANNS.ChapterIII.ComplexGeometry.Atlas Y} {b : A.Pure d}
    (g : Fundamental.Metric b)
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Bundle.Trivial X (Fin 1 → ℂ)))
    (Γ : Y × ℝ → X) (s : Side) (t : ℝ)
    (j : Y × ℝ → C.Index) (v : Y × ℝ → Fin (n+1) → E)

/-- Regular charts only need the unsigned frame read in their own source.
The factor in moving is the actual volume factor of the base. -/
structure Panel where
  c : OpenPartialHomeomorph Y (H d)
  hc : A.Admits ⟨d,c⟩
  Φ : Space (n+1) ≃L[ℝ] H d × ℝ
  preserves : MeasurePreserving Φ volume volume
  polar : PolarCoordinates P Γ period c Φ s t
  frame : ∀ p ∈ base P Γ period, ∃ L : Space (n+1) →ₗ[ℝ] Space (n+1),
      L.det = (HodgeVolume.factor g c (c p.1))⁻¹ ∧
      ∀ k, v p k =
    fderiv ℝ (C.chart (j p) ∘ Γ ∘ chart c Φ) (coords c Φ p)
      (L (Pi.basisFun ℝ _ k))

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

def Panel.transport {P : Patch E Ω (n+1)} {g : Fundamental.Metric b} {C Γ s t j v}
    (R : Panel P g C Γ s t j v) (w : C^∞⟮𝓘(ℝ,E),X;𝓘(ℝ),ℝ⟯)
    (hw : tsupport w ⊆ P.ambient) (hj : ∀ p, Γ p ∈ (C.chart (j p)).source) :
    Transport C P ((HodgeVolume.dV g).prod (volume.restrict period)) j
      (fun p => C.chart (j p) (Γ p)) (fun p => orient s (v p)) w :=
  R.polar.transport g C R.hc R.preserves measurableSet_Ico j _ w hw hj
    fun p hp => by
      obtain ⟨L,hL,hv⟩ := R.frame p hp
      let J := fderiv ℝ (C.chart (j p) ∘ Γ ∘ chart R.c R.Φ) (coords R.c R.Φ p)
      refine ⟨L.comp (moving n s 1),?_,?_⟩
      · rw [LinearMap.det_comp,det_moving,hL,div_one,mul_comm,div_eq_mul_inv]
      · apply orient_moving s 1 (J.comp L.toContinuousLinearMap)
        intro k
        rw [moving_apply]
        have he : scale n .inside 1 k = 1 := by
          cases k using Fin.cases <;> simp [scale,Side.out]
        rw [he,one_smul]
        exact hv k

def vacant (h : domain P = ∅) (ha : ∀ p : Y × ℝ, p.2 ∈ period → Γ p ∉ P.ambient)
    (w : C^∞⟮𝓘(ℝ,E),X;𝓘(ℝ),ℝ⟯)
    (hw : tsupport w ⊆ P.ambient) (hj : ∀ p, Γ p ∈ (C.chart (j p)).source) :
    Transport C P ((HodgeVolume.dV g).prod (volume.restrict period)) j
      (fun p => C.chart (j p) (Γ p)) v w := by
  refine ⟨fun _ => 0,fun _ => 0,measurable_const,Eventually.of_forall (fun _ => ENNReal.zero_lt_top),
    aemeasurable_const,?_,?_,?_⟩
  · simp [h]
  · have ha' : ∀ᵐ p ∂(HodgeVolume.dV g).prod (volume.restrict period), p.2 ∈ period :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ico)
    filter_upwards [ha'] with p hp _
    rw [(C.chart (j p)).left_inv (hj p)]
    by_contra hn
    exact ha p hp (hw (subset_tsupport _ (show Γ p ∈ Function.support w from hn)))
  · simp

variable [T2Space X] [CompactSpace X] {ι : Type} (B : ANNS.EmbeddedBoundary.Atlas E Ω (n+1) ι)

/-- For patches disjoint from the boundary neither complex coordinates
on the base nor any angular data need be chosen. -/
structure SignedAtlas where
  source : ∀ p, Γ p ∈ (C.chart (j p)).source
  local_data : ∀ i, (domain (B.patch i) = ∅ ∧
    ∀ p : Y × ℝ, p.2 ∈ period → Γ p ∉ (B.patch i).ambient) ∨
    Nonempty (Panel (B.patch i) g C Γ s t j v)

variable {g C Γ s t j v B}

def SignedAtlas.cover (D : SignedAtlas g C Γ s t j v B) :
    Cover C B ((HodgeVolume.dV g).prod (volume.restrict (Icc (0:ℝ) (2*Real.pi)))) j
      (fun p => C.chart (j p) (Γ p)) (fun p => orient s (v p)) := by
  classical
  rw [angular_seam]
  let Q := B.partition ⟨univ,isCompact_univ⟩
  refine ⟨Q,fun i => Classical.choice ?_⟩
  rcases D.local_data (Q.chart i) with ⟨he,ha⟩ | R
  · exact ⟨vacant _ g C Γ j _ he ha (Q.weight i) (Q.subordinate i) D.source⟩
  · exact ⟨(Classical.choice R).transport (Q.weight i) (Q.subordinate i) D.source⟩

end
end KT3.SerreTube.Face

#print axioms KT3.SerreTube.Face.Panel.transport
#print axioms KT3.SerreTube.Face.vacant
#print axioms KT3.SerreTube.Face.SignedAtlas.cover
