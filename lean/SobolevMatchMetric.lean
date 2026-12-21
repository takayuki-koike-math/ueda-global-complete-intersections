import SobolevMatchCore

/-! # Continuity on the product bundle and the canonical Sobolev metric -/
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
set_option maxHeartbeats 430000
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
variable [T2Space X] [∀ x, Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]


local notation "Both" => TotalSpace ((Fin r → ℂ) × (Fin r → ℂ)) (B ×ᵇ B)

def localExpansion (j : C.Index) (z : Both) : ℂ :=
  let f := ((C.trivialization j) ⟨z.proj,z.snd.1⟩).2
  let k := ((C.trivialization j) ⟨z.proj,z.snd.2⟩).2
  ∑ i, ∑ l, k (T.slot j i) * (conj (f (T.slot j l)) *
    entry gx h ⟨T.chart j,le_top⟩ ((T.chart j).e z.proj)
      (DisplayProbe.unit i) (DisplayProbe.unit l))

private theorem expand_aux {W I : Type} [AddCommGroup W] [Module ℂ W] [Fintype I]
    (G : W →ₗ[ℂ] W →ₗ⋆[ℂ] ℂ) (unit : I → W) (k f : I → ℂ) :
    G (∑ i, k i • unit i) (∑ l, f l • unit l) =
      ∑ i, ∑ l, k i * (conj (f l) * G (unit i) (unit l)) := by
  simp only [map_sum,map_smul,map_smulₛₗ,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem expansion (j : C.Index) (z : Both) (hz : z.proj ∈ (C.chart j).source) :
    raw T gx h z.proj z.snd.1 z.snd.2 = localExpansion T gx h j z := by
  have hb := C.source_subset j hz
  rw [raw_chart T gx h j hz]
  simp only [SobolevFrames.value,(C.trivialization j).coe_linearMapAt_of_mem (R := ℂ) hb]
  exact expand_aux (entry gx h ⟨T.chart j,le_top⟩ ((T.chart j).e z.proj))
    DisplayProbe.unit (fun i => ((C.trivialization j) ⟨z.proj,z.snd.2⟩).2 (T.slot j i))
    (fun i => ((C.trivialization j) ⟨z.proj,z.snd.1⟩).2 (T.slot j i))

theorem continuous_raw_on (j : C.Index) :
    ContinuousOn (fun z : Both => raw T gx h z.proj z.snd.1 z.snd.2)
      (TotalSpace.proj ⁻¹' (C.chart j).source) := by
  let e := C.trivialization j
  let U : Set Both := TotalSpace.proj ⁻¹' (C.chart j).source
  let a := T.chart j
  let A : L.Inside ⊤ := ⟨a,le_top⟩
  have hd := (FiberBundle.Prod.isInducing_diag (Fin r → ℂ) B (Fin r → ℂ) B).continuous
  let f := fun z : Both => (e ⟨z.proj,z.snd.1⟩).2
  let k := fun z : Both => (e ⟨z.proj,z.snd.2⟩).2
  have hf : ContinuousOn f U :=
    (e.continuousOn.comp hd.fst.continuousOn
      (fun _ hz => e.mem_source.mpr (C.source_subset j hz))).snd
  have hk : ContinuousOn k U :=
    (e.continuousOn.comp hd.snd.continuousOn
      (fun _ hz => e.mem_source.mpr (C.source_subset j hz))).snd
  have hbase : ContinuousOn (fun z : Both => a.e z.proj) U :=
    a.e.continuousOn.comp (FiberBundle.continuous_proj ((Fin r → ℂ) × (Fin r → ℂ)) (B ×ᵇ B)).continuousOn
      (fun _ hz => a.source ((T.source _ _).mp hz))
  have hentry (i l : Slot a.dim s p q) : ContinuousOn
      (fun z : Both => entry gx h A (a.e z.proj) (DisplayProbe.unit i) (DisplayProbe.unit l)) U :=
    (entry_smooth gx h A _ _).continuousOn.comp hbase
      (fun _ hz => a.to_domain ((T.source _ _).mp hz))
  have hsum : ContinuousOn (fun z : Both =>
      ∑ i, ∑ l, k z (T.slot j i) * (conj (f z (T.slot j l)) *
      entry gx h A (a.e z.proj) (DisplayProbe.unit i) (DisplayProbe.unit l))) U := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun l _ => ?_
    exact ((continuous_apply (T.slot j i)).comp_continuousOn hk).mul
      ((Complex.continuous_conj.comp_continuousOn ((continuous_apply (T.slot j l)).comp_continuousOn hf)).mul (hentry i l))
  apply hsum.congr
  exact fun z hz => expansion T gx h j z hz

theorem continuous_raw :
    Continuous (fun z : Both => raw T gx h z.proj z.snd.1 z.snd.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨j,hj⟩ := C.covers z.proj
  exact (continuous_raw_on T gx h j).continuousAt
    (((C.chart j).open_source.preimage (FiberBundle.continuous_proj ((Fin r → ℂ) × (Fin r → ℂ)) (B ×ᵇ B))).mem_nhds hj)

def metric : HermitianMetric.ContinuousMetric (Fin r → ℂ) B where
  form := core T gx h
  continuous_form := continuous_raw T gx h

theorem metric_spec : FiberMetric T (metric T gx h) gx h :=
  fun j _ hx u v => raw_chart T gx h j hx u v

end
end KT3.SobolevMatch
#print axioms KT3.SobolevMatch.continuous_raw
#print axioms KT3.SobolevMatch.metric
#print axioms KT3.SobolevMatch.metric_spec
