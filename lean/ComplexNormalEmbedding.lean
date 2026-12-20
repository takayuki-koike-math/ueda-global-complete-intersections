module

public import SmoothEmbeddingCriterion
public import ANNS.ChapterIII.AdjunctionMap
public import ANNS.ChapterI.TubularNeighborhood

/-! # The smooth normal neighborhood of a holomorphic embedding -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 7600

namespace ANNS.ChapterIII.ComplexGeometry
open ComplexTangent AnalyticGeometry.Adjunction NormalTube NormalGeometry

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {n m : ℕ}
    {f : Y → X} (by' : A.Pure m) (bx : AX.Pure n)

theorem Atlas.Embedding.real (h : A.Embedding AX f) :
    letI := by'.charted
    letI := bx.charted
    Manifold.IsSmoothEmbedding 𝓘(ℝ,H m) 𝓘(ℝ,H n) ∞ f := by
  let := by'.charted
  let := bx.charted
  let := by'.real ∞
  let := bx.real ∞
  refine GreeneWu.smooth_embedding_of_derivative (by'.smooth bx h.immersion.regular ∞) h.embedding ?_
  intro y v w he
  have hv := congrArg (tangentSpaceCastModel 𝓘(ℝ,H n) (f y)) he
  rw [by'.mfderiv_real bx h.immersion.regular,by'.mfderiv_real bx h.immersion.regular,
    ← mapD_at] at hv
  exact (tangentSpaceCastModel 𝓘(ℝ,H m) y).injective
    (mapD_injective bx by' f h.immersion (mem_chart_source _ y)
      (mem_chart_source _ (f y)) hv)

theorem Atlas.Embedding.normal [T2Space X] [SigmaCompactSpace X] (h : A.Embedding AX f) :
    letI := by'.charted
    letI := bx.charted
    letI := bx.real ∞
    ∀ g : NativeMetric (H n) X, Nonempty (Neighborhood g (H m) f) := by
  let := by'.charted
  let := bx.charted
  let := by'.real ∞
  let := bx.real ∞
  exact fun g => neighborhood_exists g (h.real by' bx)

end ANNS.ChapterIII.ComplexGeometry
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Embedding.real
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Embedding.normal
