import SobolevMatchFrames
import ANNS.ChapterI.BundlePrescribedValue

/-! # The actual Hermitian form on each Sobolev fiber

The compact smooth section realizing a prescribed value allows us to use
the point pairing of Chapter III to compare two local metric matrices.
-/
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.SmoothBundle ANNS.SmoothBundle.CoordinateCover Bundle MeasureTheory Set
open ComplexTangent HodgeVolume
open scoped ContDiff Manifold ComplexConjugate
namespace KT3.SobolevMatch
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6500
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 230000

variable {X : Type} [TopologicalSpace X] {n m r : ℕ} [ChartedSpace (Fin n → ℝ) X]
    {B : X → Type} [∀ x, NormedAddCommGroup (B x)] [∀ x, NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    {A : Atlas X} (b : A.Pure m)

open HolBundle HolBundle.Presentation FormTopology Hodge Hodge.DisplayProbe
open Bidegree FiberHodge

variable {C b} {s : ℕ}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H s) V)]
    {L : Presentation A V s} {p q : ℕ}
    (T : SobolevFrames C L p q)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j => (C.chart j).source))
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)
    (gx : Fundamental.Metric b) (h : L.Metric) (D : Cover L)
    (hΦ : ∀ j, MeasurePreserving (T.realCoord j) volume volume)

open scoped Bundle ComplexOrder

def raw (x : X) (u v : B x) : ℂ :=
  let j := (C.covers x).choose
  entry gx h ⟨T.chart j,le_top⟩ ((T.chart j).e x) (T.value j v) (T.value j u)

theorem eval_entry (u v : C.compatible) (j : C.Index) {x : X} (hj : x ∈ (C.chart j).source) :
    entry gx h ⟨T.chart j,le_top⟩ ((T.chart j).e x)
      (T.value j (C.glue v x)) (T.value j (C.glue u x)) =
    Hodge.point gx h (L.asMixed ⊤ p q (D.readForm p q (T.equiv D v)))
      (L.asMixed ⊤ p q (D.readForm p q (T.equiv D u))) x := by
  rw [point_chart gx h _ _ ⟨T.chart j,le_top⟩ ((T.source _ _).mp hj),pointPair,
    point_read T D v j hj,point_read T D u j hj]
  rfl

theorem raw_pos (x : X) {v : B x} (hv : v ≠ 0) : 0 < (raw T gx h x v v).re := by
  let j := (C.covers x).choose
  have hx : x ∈ (C.chart j).source := (C.covers x).choose_spec
  have hz := (T.chart j).to_domain ((T.source _ _).mp hx)
  have hn : T.value j v ≠ 0 := by
    intro he
    apply hv
    apply T.value_injective j hx
    rw [he]
    simp [SobolevFrames.value, vector]
  exact (Complex.lt_def.mp (fiber_pos (((T.chart j).baseMetric gx).pos _ hz)
    (h.eval_posDef (T.chart j) ⟨_,hz⟩) hn)).1

theorem value_add (j : C.Index) {x : X} (u v : B x) :
    T.value j (u+v) = T.value j u + T.value j v := by
  simp only [SobolevFrames.value,vector,map_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]

theorem value_smul (j : C.Index) {x : X} (r : ℂ) (u : B x) :
    T.value j (r • u) = r • T.value j u := by
  simp only [SobolevFrames.value,vector,map_smul,Pi.smul_apply,smul_eq_mul,
    Finset.smul_sum,mul_smul]

variable [T2Space X] [∀ x, Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]

theorem raw_chart (j : C.Index) {x : X} (hx : x ∈ (C.chart j).source) (u v : B x) :
    raw T gx h x u v =
      entry gx h ⟨T.chart j,le_top⟩ ((T.chart j).e x) (T.value j v) (T.value j u) := by
  obtain ⟨s,rfl⟩ := C.evaluation_surjective x u
  obtain ⟨t,rfl⟩ := C.evaluation_surjective x v
  exact (eval_entry T gx h T.cover s t _ (C.covers x).choose_spec).trans
    (eval_entry T gx h T.cover s t j hx).symm

theorem raw_conj (x : X) (u v : B x) :
    conj (raw T gx h x v u) = raw T gx h x u v := by
  obtain ⟨s,rfl⟩ := C.evaluation_surjective x u
  obtain ⟨t,rfl⟩ := C.evaluation_surjective x v
  exact (congrArg conj (eval_entry T gx h T.cover t s _ (C.covers x).choose_spec)).trans
    ((point_symm gx h _ _ x).symm.trans
      (eval_entry T gx h T.cover s t _ (C.covers x).choose_spec).symm)

@[instance_reducible]
def core (x : X) : InnerProductSpace.Core ℂ (B x) where
  inner := raw T gx h x
  conj_inner_symm u v := raw_conj T gx h x _ _
  re_inner_nonneg u := by
    change 0 ≤ (raw T gx h x u u).re
    by_cases hu : u = 0
    · simp [hu,raw,SobolevFrames.value,vector]
    exact (raw_pos T gx h x hu).le
  add_left u v w := by
    simp only [raw,value_add,map_add]
  smul_left v w r := by
    simp only [raw,value_smul,map_smulₛₗ,smul_eq_mul]
  definite v he := by
    by_contra hn
    have hpos := raw_pos T gx h x hn
    rw [he] at hpos
    exact (lt_irrefl 0) hpos

end
end KT3.SobolevMatch
#print axioms KT3.SobolevMatch.raw_chart
#print axioms KT3.SobolevMatch.core
