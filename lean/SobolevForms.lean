import SobolevFormsDescent

/-! # The Sobolev section space and ANNS global smooth forms

The isomorphism is independent of the choice of Dolbeault cover.
Both directions are continuous before passing to any Sobolev completion.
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

theorem lifts (u : C.compatible) :
    ∃ v : P.Form ⊤ p q, T.cover.record p q v = T.families u.val :=
  (T.cover.range_iff p q _).mpr ((T.matches_iff u.val).mpr u.property)

def assemble : C.compatible →ₗ[ℂ] P.Form ⊤ p q where
  toFun u := (T.lifts u).choose
  map_add' u v := by
    apply T.cover.record_injective p q
    rw [map_add,(T.lifts _).choose_spec,(T.lifts _).choose_spec,(T.lifts _).choose_spec]
    exact map_add T.families u.val v.val
  map_smul' c u := by
    apply T.cover.record_injective p q
    rw [map_smul,(T.lifts _).choose_spec,(T.lifts _).choose_spec]
    exact map_smul T.families c u.val

theorem record_assemble (u : C.compatible) :
    T.cover.record p q (T.assemble u) = T.families u.val :=
  (T.lifts u).choose_spec

theorem assemble_bijective : Function.Bijective T.assemble := by
  constructor
  · intro u v h
    apply Subtype.ext
    apply T.families.injective
    rw [← T.record_assemble,← T.record_assemble,h]
  · intro v
    let f := T.families.symm (T.cover.record p q v)
    have h : T.families f = T.cover.record p q v := T.families.apply_symm_apply _
    have hf : f ∈ C.compatible := (T.matches_iff f).mp
      ((T.cover.range_iff p q _).mp ⟨v,h.symm⟩)
    exact ⟨⟨f,hf⟩, T.cover.record_injective p q ((T.record_assemble ⟨f,hf⟩).trans h)⟩

def equiv (D : Cover P) : C.compatible ≃ₗ[ℂ] D.Global p q :=
  (LinearEquiv.ofBijective T.assemble T.assemble_bijective).trans (D.readForm p q).symm

theorem point_equiv (D : Cover P) (u : C.compatible) (j : C.Index) {x : X}
    (hx : x ∈ (C.chart j).source) (i : Fin s) :
    Form.point (D.readForm p q (T.equiv D u)) (T.chart j) x i =
      vector (fun l => (C.trivialization j).linearMapAt ℂ x (C.glue u x) (T.slot j l)) i := by
  have hj := (T.source _ _).mp hx
  change Form.point (T.assemble u) (T.chart j) x i = T.value j (C.glue u x) i
  rw [← T.cover.record_point p q _ (j := j) hj _ hj,T.record_assemble,C.glue_eq _ j hx]
  exact T.piece_value _ _ hx i

theorem jet_equiv (u : C.compatible) :
    T.cover.jetMap p q (T.equiv T.cover u) = T.families u.val :=
  T.record_assemble u

def continuousEquiv : C.compatible ≃L[ℂ] T.cover.Global p q where
  toLinearEquiv := T.equiv T.cover
  continuous_toFun := by
    apply (T.cover.induced p q).continuous_iff.mpr
    exact (T.families.continuous.comp continuous_subtypeVal).congr fun u =>
      (T.jet_equiv u).symm
  continuous_invFun := by
    apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    apply (T.families.symm.continuous.comp (T.cover.induced p q).continuous).congr
    intro f
    change T.families.symm (T.cover.jetMap p q f) = ((T.equiv T.cover).symm f).val
    apply T.families.injective
    rw [ContinuousLinearEquiv.apply_symm_apply,← T.jet_equiv,LinearEquiv.apply_symm_apply]

def change (D : Cover P) : C.compatible ≃L[ℂ] D.Global p q :=
  T.continuousEquiv.trans (T.cover.changeCover p q D)

theorem change_eq (D : Cover P) : (T.change D).toLinearEquiv = T.equiv D := by
  ext u
  rfl

end SobolevFrames
end
end KT3

#print axioms KT3.SobolevFrames.equiv
#print axioms KT3.SobolevFrames.point_equiv
#print axioms KT3.SobolevFrames.change
#print axioms KT3.SobolevFrames.change_eq
