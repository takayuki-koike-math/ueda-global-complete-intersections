import PatchContraction
import ChartProjection

/-! # Retraction of horizontal directions in a residue patch -/

open CategoryTheory TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open scoped Classical Topology ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7800
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 220000

namespace KT3.ResidueStalks.Patch
open KT3.SerreTube
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (P : Patch i bx by') {y : Y} (hy : i.val.base y ∈ P.U)
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

def project (_hy : i.val.base y ∈ P.U) (L : E ≃L[ℝ] H (q+1+1))
    (M : B ≃L[ℝ] H (q+1)) (p : X → Y) : E →L[ℝ] B :=
  M.symm.toContinuousLinearMap.comp
    ((fderiv ℝ ((by'.coord P.p) ∘ p ∘ (bx.coord P.q).symm)
      (bx.coord P.q (i.val.base y))).comp L.toContinuousLinearMap)

include hi in
theorem project_left (L : E ≃L[ℝ] H (q+1+1)) (M : B ≃L[ℝ] H (q+1)) (p : X → Y)
    (hs : letI := bx.charted
          letI := by'.charted
          ContMDiffAt 𝓘(ℝ,H (q+1+1)) 𝓘(ℝ,H (q+1)) ∞ p (i.val.base y))
    (he : ∀ t, p (i.val.base t) = t) (b : B) :
    P.project hy L M p (P.directions hy L M b) = b := by
  have ht : L (P.directions hy L M b) =
      fderiv ℂ ((bx.coord P.q) ∘ i.val.base ∘ (by'.coord P.p).symm)
        (by'.coord P.p y) (M b) :=
    DisplayRead.tangent_apply i (P.D hy M) (P.J hy L) b
  change M.symm (fderiv ℝ ((by'.coord P.p) ∘ p ∘ (bx.coord P.q).symm)
      (bx.coord P.q (i.val.base y)) (L (P.directions hy L M b))) = b
  rw [ht,bx.coord_retraction by' (immersion hi).regular (P.domain hy) (P.sourceX hy)
    hs he (M b),M.symm_apply_apply]

end
end KT3.ResidueStalks.Patch
#print axioms KT3.ResidueStalks.Patch.project_left
