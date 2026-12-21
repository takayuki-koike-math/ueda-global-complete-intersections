import ANNS.ChapterIII.PairedAtlas
import ANNS.ChapterIII.PairedLebesgue
import ANNS.ChapterIII.FormDisplay

/-! # Paired real charts for arbitrary admitted bundle displays

Use the ANNS interleaving of real and imaginary parts. The underlying real
manifold is `Atlas.Paired.charted` with `Atlas.Paired.smooth`. A display can
have a smaller base than its ambient chart, so we restrict to that base.
-/

open TopologicalSpace Bundle MeasureTheory
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ComplexTangent HolBundle HolBundle.Presentation
open Atlas.Paired (Model)
open AnalyticGeometry.Integration.Restriction
open scoped Manifold ContDiff

namespace KT3.FrameAtlas
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {m s : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H s) V)]
    {P : Presentation A V s} (b : A.Pure m) (a : P.Display)

include b in
theorem dimension {x : X} (hx : x ∈ a.base) : a.dim = m :=
  (Atlas.dim_eq a.admitted (a.source hx)).symm.trans (b x)

variable (ha : a.dim = m)

private def joinOfEq {j k : ℕ} (e : j = k) : Model k ≃L[ℝ] H j := by
  cases e
  exact Atlas.Paired.join _

def realCoord : Model m ≃L[ℝ] H a.dim := joinOfEq ha

theorem preserving : MeasurePreserving (realCoord a ha) volume volume := by
  cases ha
  exact paired_lebesgue _

def chart : OpenPartialHomeomorph X (Model m) :=
  (a.e.restrOpen a.base a.base.isOpen).transHomeomorph (realCoord a ha).symm.toHomeomorph

theorem source : (chart a ha).source = (a.base : Set X) := by
  ext x
  exact ⟨fun hx => hx.2,fun hx => ⟨a.source hx,hx⟩⟩

theorem target : (chart a ha).target = realCoord a ha ⁻¹' (a.domain : Set (H a.dim)) := by
  ext y
  change (realCoord a ha) y ∈ (a.e.restrOpen a.base a.base.isOpen).target ↔ _
  rfl

theorem read (x : X) : realCoord a ha (chart a ha x) = a.e x :=
  (realCoord a ha).apply_symm_apply _

theorem read_symm (z : Model m) : (chart a ha).symm z = a.e.symm (realCoord a ha z) := rfl

theorem smooth :
    letI := Atlas.Paired.charted b
    chart a ha ∈ IsManifold.maximalAtlas 𝓘(ℝ,Model m) ∞ X := by
  let := Atlas.Paired.charted b
  let := Atlas.Paired.smooth b ∞
  apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
  · intro x hx
    apply ContMDiffAt.contMDiffWithinAt
    refine _root_.contMDiffAt_iff.mpr ⟨(chart a ha).continuousAt hx,?_⟩
    have hx' : x ∈ a.base := by rwa [source] at hx
    have h := (Atlas.change_id (b.admitted x) a.admitted).forward _
      (Atlas.overlap_mem (e := Homeomorph.refl X) (b.mem x) (a.source hx'))
    have he : Atlas.Paired.join m (Atlas.Paired.coord b x x) = b.coord x x :=
      (Atlas.Paired.join m).apply_symm_apply _
    rw [← he] at h
    have hd := (h.contDiffAt (n := ∞)).restrict_scalars ℝ
    exact ((realCoord a ha).symm.contDiff.contDiffAt.comp _
      (hd.comp _ (Atlas.Paired.join m).contDiff.contDiffAt)).contDiffWithinAt
  · intro y hy
    apply ContMDiffAt.contMDiffWithinAt
    refine _root_.contMDiffAt_iff.mpr ⟨(chart a ha).continuousAt_symm hy,?_⟩
    have hy' : realCoord a ha y ∈ a.domain := by rwa [target] at hy
    let x := a.e.symm (realCoord a ha y)
    have h := (Atlas.change_id a.admitted (b.admitted x)).forward (realCoord a ha y)
      (Atlas.overlap_source.mpr ⟨hy'.1,b.mem x⟩)
    have hd := (h.contDiffAt (n := ∞)).restrict_scalars ℝ
    exact ((Atlas.Paired.join m).symm.contDiff.contDiffAt.comp _
      (hd.comp _ (realCoord a ha).contDiff.contDiffAt)).contDiffWithinAt

end
end KT3.FrameAtlas

#print axioms KT3.FrameAtlas.dimension
#print axioms KT3.FrameAtlas.preserving
#print axioms KT3.FrameAtlas.read
#print axioms KT3.FrameAtlas.smooth
