import SobolevFormsFrames

/-! # Change of coordinates for smooth coefficient families

The two pullbacks include the zero extension outside each chart. Both
are continuous for the topologies given by all compact seminorms. -/
open CategoryTheory TopologicalSpace Bundle Set
open ANNS ANNS.SmoothBundle ANNS.SmoothFunctions
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation FormTopology Hodge Hodge.DisplayProbe
open Bidegree ComplexTangent
open scoped Manifold ContDiff

namespace KT3
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X : Type} [TopologicalSpace X] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {r : ℕ}
    {B : X → Type} [∀ x, AddCommGroup (B x)] [∀ x, Module ℂ (B x)]
    [∀ x, TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    {A : Atlas X} {s : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H s) V)]

namespace SobolevFrames

variable {C : CoordinateCover (E := E) (r := r) B} {P : Presentation A V s}
    {p q : ℕ} (T : SobolevFrames C P p q)

def toComplex (j : C.Index) :
    Space (C.chart j).open_target (C.compact j) →L[ℂ] smooth (T.chart j) :=
  pullback _ _ _ _ (C.compact_locally j) (openCompactCover_locally _)
    (T.realCoord j).symm (T.realCoord j).symm.contDiff.contDiffOn (T.backward j)

def toReal (j : C.Index) :
    smooth (T.chart j) →L[ℂ] Space (C.chart j).open_target (C.compact j) :=
  pullback _ _ _ _ (openCompactCover_locally _) (C.compact_locally j)
    (T.realCoord j) (T.realCoord j).contDiff.contDiffOn (T.forward j)

theorem toComplex_apply (j : C.Index) (f : Space (C.chart j).open_target (C.compact j))
    {y : H (T.chart j).dim} (hy : y ∈ (T.chart j).domain) :
    (T.toComplex j f).val y = f.val ((T.realCoord j).symm y) :=
  pullbackLM_apply _ (T.realCoord j).symm.contDiff.contDiffOn (T.backward j) f hy

theorem toReal_apply (j : C.Index) (f : smooth (T.chart j)) {y : E}
    (hy : y ∈ (C.chart j).target) :
    (T.toReal j f).val y = f.val (T.realCoord j y) :=
  pullbackLM_apply _ (T.realCoord j).contDiff.contDiffOn (T.forward j) f hy

def spaces (j : C.Index) :
    Space (C.chart j).open_target (C.compact j) ≃L[ℂ] smooth (T.chart j) where
  __ := T.toComplex j
  invFun := T.toReal j
  continuous_invFun := (T.toReal j).continuous
  left_inv f := by
    apply Subtype.ext
    funext y
    change (T.toReal j (T.toComplex j f)).val y = f.val y
    by_cases hy : y ∈ (C.chart j).target
    · rw [T.toReal_apply _ _ hy,T.toComplex_apply _ _ (T.forward _ hy),
        ContinuousLinearEquiv.symm_apply_apply]
    · rw [(T.toReal j _).property.2 y hy,f.property.2 y hy]
  right_inv f := by
    apply Subtype.ext
    funext y
    change (T.toComplex j (T.toReal j f)).val y = f.val y
    by_cases hy : y ∈ (T.chart j).domain
    · rw [T.toComplex_apply _ _ hy,T.toReal_apply _ _ (T.backward _ hy),
        ContinuousLinearEquiv.apply_symm_apply]
    · rw [(T.toComplex j _).property.2 y hy,f.property.2 y hy]

def families : C.Family ≃L[ℂ] T.cover.Family p q where
  toFun f j i J K := T.spaces j (f j (T.slot j (i,J,K)))
  invFun f j l :=
    let t := (T.slot j).symm l
    (T.spaces j).symm (f j t.1 t.2.1 t.2.2)
  map_add' f g := funext fun j => funext fun i => funext fun J => funext fun K =>
    map_add (T.spaces j) (f j (T.slot j (i,J,K))) (g j (T.slot j (i,J,K)))
  map_smul' c f := funext fun j => funext fun i => funext fun J => funext fun K =>
    map_smul (T.spaces j) c (f j (T.slot j (i,J,K)))
  left_inv f := by
    funext j l
    dsimp only
    rw [ContinuousLinearEquiv.symm_apply_apply,Equiv.apply_symm_apply]
  right_inv f := by
    funext j i J K
    dsimp only
    rw [Equiv.symm_apply_apply,ContinuousLinearEquiv.apply_symm_apply]
  continuous_toFun := continuous_pi fun j => continuous_pi fun i => continuous_pi fun J =>
    continuous_pi fun K => (T.spaces j).continuous.comp
      ((continuous_apply (T.slot j (i,J,K))).comp (continuous_apply j))
  continuous_invFun := continuous_pi fun j => continuous_pi fun l =>
    let t := (T.slot j).symm l
    (T.spaces j).symm.continuous.comp ((continuous_apply t.2.2).comp
      ((continuous_apply t.2.1).comp ((continuous_apply t.1).comp (continuous_apply j))))

end SobolevFrames
end
end KT3

#print axioms KT3.SobolevFrames.spaces
#print axioms KT3.SobolevFrames.families
