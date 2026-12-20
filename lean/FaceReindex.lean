import FaceAtlas
import FaceJacobian

/-! # Pulling a local face transport back along a measure-preserving rearrangement -/

namespace KT3.SerreTube
open Filter Topology MeasureTheory TopologicalSpace Bundle Set
open ANNS ANNS.ManifoldExteriorDerivative ANNS.ManifoldSimplexCurrents
open ANNS.EmbeddedBoundary ANNS.ManifoldFormMaps ANNS.ChartOpenForms
open BoxFormStokes
open scoped ContDiff Manifold ENNReal
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 6500
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite

namespace Face
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] {n : ℕ} {Ω : Set X}
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial X (Fin 1 → ℂ)))
    (P : EmbeddedBoundary.Patch E Ω n)

variable {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
    (j : Z → C.Index) (y : Z → E) (v : Z → Fin n → E)
    (w : C^∞⟮𝓘(ℝ,E),X;𝓘(ℝ),ℝ⟯)


variable {C P μ j y v w}

def Transport.reindex {W : Type} [MeasurableSpace W] {ν : Measure W}
    (D : Transport C P μ j y v w) {ξ : W → Z} (he : MeasurePreserving ξ ν μ) :
    Transport C P ν (j ∘ ξ) (y ∘ ξ) (v ∘ ξ) w := by
  have hm : MeasurePreserving ξ (ν.withDensity (D.ρ ∘ ξ)) (μ.withDensity D.ρ) := by
    refine ⟨he.measurable,?_⟩
    rw [← ANNS.ChapterIII.ComplexGeometry.HodgeVolume.map_weighted he.measurable.aemeasurable D.measurable,he.map_eq]
  have hσ := D.aemeasurable.comp_quasiMeasurePreserving hm.quasiMeasurePreserving
  refine ⟨D.σ ∘ ξ,D.ρ ∘ ξ,D.measurable.comp he.measurable,
    he.quasiMeasurePreserving.ae D.finite,hσ,?_,
    he.quasiMeasurePreserving.ae D.zero,he.quasiMeasurePreserving.ae D.frames⟩
  have hd : AEMeasurable D.σ ((ν.withDensity (D.ρ ∘ ξ)).map ξ) := by
    rw [hm.map_eq]
    exact D.aemeasurable
  rw [← hd.map_map_of_aemeasurable he.measurable.aemeasurable,hm.map_eq,D.measure]

/-- The physical point must agree. The chart index, point coordinates and
vectors need agree only on the part seen by the current patch. -/
def Compatible (C : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial X (Fin 1 → ℂ)))
    (P : EmbeddedBoundary.Patch E Ω n) (μ : Measure Z)
    (j j' : Z → C.Index) (y y' : Z → E) (v v' : Z → Fin n → E) : Prop :=
  ∀ᵐ p ∂μ, (C.chart (j p)).symm (y p) = (C.chart (j' p)).symm (y' p) ∧
    ((C.chart (j p)).symm (y p) ∈ P.ambient →
      j p = j' p ∧ y p = y' p ∧ v p = v' p)

def Transport.replace (D : Transport C P μ j y v w)
    {j' : Z → C.Index} {y' : Z → E} {v' : Z → Fin n → E}
    (ha : Compatible C P μ j j' y y' v v') : Transport C P μ j' y' v' w := by
  refine ⟨D.σ,D.ρ,D.measurable,D.finite,D.aemeasurable,D.measure,?_,?_⟩
  · filter_upwards [ha,D.zero] with p hp h hh
    rw [← hp.1]
    exact h hh
  · filter_upwards [ha,D.frames] with p hp h hh
    have hr := h hh
    have hx : (C.chart (j p)).symm (y p) ∈ P.ambient := by
      rw [← hr.2.2.1]
      exact (P.maps (P.face_mem hr.1)).2
    obtain ⟨hj,hy,hv⟩ := hp.2 hx
    rw [← hj,← hy,← hv]
    exact hr

variable (C P μ j y v)

structure LocalTransport (w : C^∞⟮𝓘(ℝ,E),X;𝓘(ℝ),ℝ⟯) where
  a : Z → C.Index
  z : Z → E
  r : Z → Fin n → E
  localChange : Transport C P μ a z r w
  ξ : Z → Z
  preserves : MeasurePreserving ξ μ μ
  compat : Compatible C P μ (a ∘ ξ) j (z ∘ ξ) y (r ∘ ξ) v

variable [T2Space X] [CompactSpace X] {ι : Type}
    (B : EmbeddedBoundary.Atlas E Ω n ι)

/-- Each chart may choose its own parametrization. The global test data are
compared with each local parametrization after a measure-preserving map. -/
def Cover.ofLocal
    (h : ∀ i (w : C^∞⟮𝓘(ℝ,E),X;𝓘(ℝ),ℝ⟯), tsupport w ⊆ (B.patch i).ambient →
      Nonempty (LocalTransport C (B.patch i) μ j y v w)) :
    Cover C B μ j y v := by
  let D := B.partition ⟨univ,isCompact_univ⟩
  refine ⟨D,fun i => ?_⟩
  let R := Classical.choice (h (D.chart i) (D.weight i) (D.subordinate i))
  exact (R.localChange.reindex R.preserves).replace R.compat

end Face
end
end KT3.SerreTube

#print axioms KT3.SerreTube.Face.Transport.reindex
#print axioms KT3.SerreTube.Face.Transport.replace
#print axioms KT3.SerreTube.Face.Cover.ofLocal
