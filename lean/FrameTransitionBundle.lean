import FrameTransitionCore

/-! # Smooth structure of the fixed-bidegree vector bundle

Pass from complex transition operators to the real smooth structure of
the same native bundle, using ANNS restriction of scalars for the charts.
-/
open CategoryTheory TopologicalSpace Bundle Set
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation Hodge Hodge.DisplayProbe
open Bidegree Bidegree.FiberHodge Bidegree.WithFrame ComplexTangent
open scoped Classical TensorProduct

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
    {p q r : ℕ} (D : FormTopology.Cover P)
    (slot : ∀ j, Slot (D.chart j).dim s p q ≃ Fin r)
    (h : ∀ i j, ContinuousOn (changeMap (D.chart j) (D.chart i) (slot j) (slot i))
      ((D.chart i).base ∩ (D.chart j).base : Set X))

open scoped Manifold ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]

theorem smoothBundle (hs : ∀ i j, ContMDiffOn 𝓘(ℝ,E)
    𝓘(ℝ,(Fin r → ℂ) →L[ℂ] (Fin r → ℂ)) ∞
    (changeMap (D.chart j) (D.chart i) (slot j) (slot i))
    ((D.chart i).base ∩ (D.chart j).base : Set X)) :
    ContMDiffVectorBundle ∞ (Fin r → ℂ) (Fiber D slot h) 𝓘(ℝ,E) where
  contMDiffOn_coordChangeL := by
    rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    let L := ContinuousLinearMap.restrictScalarsL ℂ (Fin r → ℂ) (Fin r → ℂ) ℝ ℝ
    apply (L.contMDiff.comp_contMDiffOn (hs i j)).congr
    intro x hx
    apply ContinuousLinearMap.ext
    intro v
    have he := congrArg (fun K : (Fin r → ℂ) →L[ℝ] (Fin r → ℂ) => K v)
      (ANNS.ComplexBundle.coordChange_restrict
        ((core D slot h).localTriv i) ((core D slot h).localTriv j) hx)
    exact he.symm.trans ((core D slot h).localTriv_coordChange_eq i j hx v)

end
end KT3.FrameTransition
#print axioms KT3.FrameTransition.smoothBundle
