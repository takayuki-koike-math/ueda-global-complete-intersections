import SobolevFormsLocal

/-! # Compactly supported local tests in arbitrary bidegree

An arbitrary smooth vector test supported inside the real chart extends
to an actual smooth ANNS form by reconstruction and extension by zero.
-/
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

variable {a b t : ℕ} (D : Cover P) (j : C.Index)
    (σ : Slot (T.chart j).dim s a b ≃ Fin t)

def supported (u : D.Global a b) : Prop :=
  ∃ K : Set X, IsCompact K ∧ K ⊆ (T.chart j).base ∧
    ∀ c : P.Display, ∀ x ∈ c.base, x ∉ K → ∀ i, Form.point (D.readForm a b u) c x i = 0

variable (w : E → Fin t → ℂ) (hw : ContDiffOn ℝ ∞ w (C.chart j).target)

def localCoeffs (hw : ContDiffOn ℝ ∞ w (C.chart j).target) :
    FormTopology.Coeff (T.chart j) a b := fun i J K =>
  T.toComplex j ⟨(C.chart j).target.indicator (fun y => w y (σ (i,J,K))),
    (contDiffOn_pi.mp hw (σ (i,J,K))).congr (fun _ hy => indicator_of_mem hy _),
    fun _ hy => indicator_of_notMem hy _⟩

theorem localCoeffs_apply {y : E} (hy : y ∈ (C.chart j).target)
    (i : Slot (T.chart j).dim s a b) :
    (T.localCoeffs j σ w hw i.1 i.2.1 i.2.2).val (T.realCoord j y) = w y (σ i) := by
  rw [localCoeffs,T.toComplex_apply _ _ (T.forward _ hy),
    ContinuousLinearEquiv.symm_apply_apply]
  exact indicator_of_mem hy (fun z => w z (σ i))

include hw in
theorem extend [T2Space X] (hc : HasCompactSupport w) (hs : tsupport w ⊆ (C.chart j).target) :
    ∃ u : D.Global a b, T.supported D j u ∧ EqOn (T.fields D j σ u) w (C.chart j).target := by
  let c := T.chart j
  let d := C.chart j
  let K := d.symm '' tsupport w
  have hk : IsCompact K := IsCompact.image_of_continuousOn hc (d.continuousOn_symm.mono hs)
  have hsub : K ⊆ c.base := by
    rintro _ ⟨y,hy,rfl⟩
    exact (T.source _ _).mp (d.map_target (hs hy))
  let f := T.localCoeffs j σ w hw
  let v : P.Form c.base a b := (frameCoeffs c a b).symm f
  have hv (x : X) (hx : x ∈ c.base) (hn : x ∉ K) (i : Fin s) :
      Form.point v c x i = 0 := by
    have hx' := (T.source _ _).mpr hx
    have he : w (d x) = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hn ⟨d x,h,d.left_inv hx'⟩)
    rw [point_formula _ _ _ f hx]
    refine Finset.sum_eq_zero fun J _ => Finset.sum_eq_zero fun L _ => ?_
    have hh := T.localCoeffs_apply j σ w hw (d.map_source hx') (i,J,L)
    rw [T.read _ _ hx',he] at hh
    exact (congrArg (fun z : ℂ => z • monomial J L) hh).trans (zero_smul _ _)
  let c' : P.Inside ⊤ := ⟨c,le_top⟩
  obtain ⟨u,hu,_⟩ := (zeroValues_smooth c' v hk.isClosed hsub hv).assemble
  have hz (l : P.Display) (x : X) (hx : x ∈ l.base) (hn : x ∉ K) (i : Fin s) :
      Form.point u l x i = 0 := by
    rw [hu l x hx trivial,zeroValues]
    split
    · rename_i h
      rw [Form.point_change _ _ c hx h h]
      exact Finset.sum_eq_zero fun _ _ => by rw [hv _ h hn,map_zero,smul_zero]
    · rfl
  have hcut : P.restrictForm a b (le_top : c.base ≤ ⊤) u = v := by
    apply Form.point_ext
    intro l x hx hx' i
    rw [Form.point_restrict _ _ _ hx hx',hu _ _ hx trivial,zeroValues,ite_eq_left hx']
  have hr : restrictTo c a b u = f := by
    rw [restrictTo,LinearMap.comp_apply,hcut]
    exact (frameCoeffs c a b).apply_symm_apply f
  refine ⟨(D.readForm a b).symm u,⟨K,hk,hsub,?_⟩,?_⟩
  · rw [LinearEquiv.apply_symm_apply]
    exact hz
  intro y hy
  funext l
  obtain ⟨i,rfl⟩ := σ.surjective l
  rw [T.fields_apply _ _ _ _ hy,LinearEquiv.apply_symm_apply,hr]
  exact T.localCoeffs_apply j σ w hw hy i

end SobolevFrames
end
end KT3

#print axioms KT3.SobolevFrames.extend
