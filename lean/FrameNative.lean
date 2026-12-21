import FrameTransitionBundle
import FrameSmoothAtlas

/-! # A canonical smooth bundle of fixed-bidegree forms -/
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

    {m : ℕ} (b : A.Pure m) (D : FormTopology.Cover P)

/-- Remove empty charts before identifying all coefficient spaces with
one fixed copy of complex Euclidean space. -/
def live : FormTopology.Cover P where
  I := { j : D.I // ((D.chart j).base : Set X).Nonempty }
  count := inferInstance
  chart j := D.chart j.val
  covers x := by
    obtain ⟨j,h⟩ := D.covers x
    exact ⟨⟨j,x,h⟩,h⟩

include b in
theorem dim_live (j : (live D).I) : ((live D).chart j).dim = m := by
  obtain ⟨x,hx⟩ := j.property
  exact (Atlas.dim_eq (D.chart j.val).admitted ((D.chart j.val).source hx)).symm.trans (b x)

variable (p q : ℕ)

abbrev size (m s p q : ℕ) := Fintype.card (Slot m s p q)

def slots (b : A.Pure m) (D : FormTopology.Cover P) (p q : ℕ) (j : (live D).I) : Slot ((live D).chart j).dim s p q ≃ Fin (size m s p q) :=
  Fintype.equivFinOfCardEq (by rw [dim_live b D j])

theorem overlap (i j : (live D).I) :
    ContinuousOn (changeMap ((live D).chart j) ((live D).chart i)
      (slots b D p q j) (slots b D p q i))
      (((live D).chart i).base ∩ ((live D).chart j).base : Set X) :=
  changeMap_continuous _ _ _ _ b

abbrev native := Fiber (live D) (slots b D p q) (overlap b D p q)

theorem smooth_native :
    letI := Atlas.Paired.charted b
    ContMDiffVectorBundle ∞ (Fin (size m s p q) → ℂ) (native b D p q)
      𝓘(ℝ,Atlas.Paired.Model m) := by
  let := Atlas.Paired.charted b
  exact smoothBundle _ _ _ (fun _ _ => changeMap_smooth_atlas _ _ _ _ b)

end
end KT3.FrameTransition
#print axioms KT3.FrameTransition.dim_live
#print axioms KT3.FrameTransition.slots
#print axioms KT3.FrameTransition.smooth_native
