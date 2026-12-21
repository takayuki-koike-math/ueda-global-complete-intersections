import FrameNative
import FrameAtlas

/-! # Simultaneous real charts and holomorphic frames on the native bundle -/
open CategoryTheory TopologicalSpace Bundle Set
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Hodge Hodge.DisplayProbe
open Bidegree Bidegree.FiberHodge Bidegree.WithFrame ComplexTangent
open scoped Classical TensorProduct

open ANNS.SmoothBundle ANNS.SmoothFunctions
open scoped Manifold ContDiff

namespace KT3.FrameTransition
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X : Type} [TopologicalSpace X]
    {A : Atlas X} {s : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H s) V)]
    {P : Presentation A V s}

    {m : ℕ} (b : A.Pure m) (D : FormTopology.Cover P) (p q : ℕ)

open Atlas.Paired (Model)

def coverNative :
    letI := Atlas.Paired.charted b
    CoordinateCover (E := Model m) (r := size m s p q) (native b D p q) := by
  letI := Atlas.Paired.charted b
  let Z := core (live D) (slots b D p q) (overlap b D p q)
  exact {
    Index := (live D).I
    countable := (live D).count
    chart := fun j => FrameAtlas.chart ((live D).chart j) (dim_live b D j)
    chart_smooth := fun j => FrameAtlas.smooth b _ (dim_live b D j)
    trivialization := Z.localTriv
    trivialization_mem := fun j => ⟨j,rfl⟩
    source_subset := fun j => by rw [FrameAtlas.source]; exact Set.Subset.rfl
    covers := fun x => by
      obtain ⟨j,hj⟩ := (live D).covers x
      exact ⟨j,by rw [FrameAtlas.source]; exact hj⟩
    compact := fun j => openCompactCover (FrameAtlas.chart _ (dim_live b D j)).open_target
    compact_locally := fun j =>
      openCompactCover_locally (FrameAtlas.chart _ (dim_live b D j)).open_target }

def frames :
    letI := Atlas.Paired.charted b
    SobolevFrames (coverNative b D p q) P p q := by
  letI := Atlas.Paired.charted b
  have src (j : (live D).I) (x : X) :
      x ∈ ((coverNative b D p q).chart j).source ↔ x ∈ ((live D).chart j).base :=
    Set.ext_iff.mp (FrameAtlas.source _ (dim_live b D j)) x
  exact {
    chart := (live D).chart
    source := src
    realCoord := fun j => FrameAtlas.realCoord _ (dim_live b D j)
    read := fun j x _ => FrameAtlas.read _ (dim_live b D j) x
    slot := slots b D p q
    transition := fun j k x hj hk v i => transition (live D) (slots b D p q) (overlap b D p q)
      j k x ((src j x).mp hj) ((src k x).mp hk) v i }

theorem frames_preserving :
    letI := Atlas.Paired.charted b
    ∀ j, MeasureTheory.MeasurePreserving ((frames b D p q).realCoord j)
      MeasureTheory.volume MeasureTheory.volume :=
  fun j => FrameAtlas.preserving _ (dim_live b D j)

end
end KT3.FrameTransition
#print axioms KT3.FrameTransition.coverNative
#print axioms KT3.FrameTransition.frames
#print axioms KT3.FrameTransition.frames_preserving
