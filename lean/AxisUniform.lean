import ProjectedFamily
import ParallelFrameLimit
import PoleLocal

/-! # Propagation of the reference phase on a fixed convex compact set

The connection difference tends to zero uniformly on compact sets by
real-linearity in the two finite-dimensional parameters. A normalization
at one point therefore suffices for any choice of local parallel frames.
-/
namespace KT3.SerreRestriction
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ScalarExteriorProduct Step2Flat
open ANNS.ManifoldExteriorDerivative
open StructureDual CanonicalDual IdealSequence SerreTube KahlerOne
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 220000


open ANNS.ChapterIII.ComplexTangent Set
namespace StepTwo

section
variable {E G B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [NormedAddCommGroup B] [NormedSpace ℝ B] {K U : Set E}

omit [NormedSpace ℝ E] in
theorem compact_linear_zero (P : G →ₗ[ℝ] E → B) (hK : IsCompact K)
    (hp : ∀ g, ContinuousOn (P g) K) {g : ℕ → G} (hg : Tendsto g atTop (𝓝 0)) :
    TendstoUniformlyOn (fun n x => P (g n) x) 0 atTop K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let L : G →ₗ[ℝ] C(K,B) :=
    { toFun := fun a => ⟨K.domRestrict (P a), continuousOn_iff_continuous_domRestrict.mp (hp a)⟩
      map_add' := by
        intro a b
        apply ContinuousMap.ext
        intro x
        change P (a+b) x.val = P a x.val + P b x.val
        rw [map_add]
        rfl
      map_smul' := by
        intro a b
        apply ContinuousMap.ext
        intro x
        change P (a • b) x.val = a • P b x.val
        rw [map_smul]
        rfl }
  have ht := (L.continuous_of_finiteDimensional.tendsto _).comp hg
  rw [map_zero] at ht
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn
  intro x hx
  exact (dist_comm _ _).trans_lt ((ContinuousMap.dist_lt_iff hε).mp hn ⟨x,hx⟩)

theorem frame_tail {α β : ℕ → E → Form E 1} (c : ℕ → ℂ) (e : ℕ → E → ℂ)
    (ho : IsOpen U) (hK : IsCompact K) (hs : K ⊆ U) (hcv : Convex ℝ K)
    {z₀ : E} (hz : z₀ ∈ K) (hc : ∀ n, ‖c n‖ = 1)
    (hl : Tendsto (fun n => c n * e n z₀) atTop (𝓝 1))
    (he : ∀ᶠ n in atTop, ∃ T : TubeFrame U (α n) (β n), EqOn T.ε (e n) K)
    (hd : TendstoUniformlyOn (β - α) 0 atTop K) :
    TendstoUniformlyOn (fun n z => c n * e n z) (fun _ => 1) atTop K := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  let ν := fun n => max m n
  have hν : ∀ᶠ n in atTop, ν n = n := (eventually_ge_atTop m).mono fun _ hn => max_eq_right hn
  choose T hT using fun n => hm (ν n) (le_max_left _ _)
  let R := fun n => (T n).rotate (c (ν n)) (hc _)
  have hr : ∀ᶠ n in atTop, EqOn (R n).ε (fun z => c n * e n z) K := by
    filter_upwards [hν] with n hn
    intro z hz'
    rw [show (R n).ε z = c (ν n) * (T n).ε z from (T n).rotate_eval _ _ _, hT n hz',hn]
  have h₀ : Tendsto (fun n => (R n).ε z₀) atTop (𝓝 1) :=
    hl.congr' (hr.mono fun _ h => (h hz).symm)
  have hd' : TendstoUniformlyOn ((β ∘ ν) - (α ∘ ν)) 0 atTop K := by
    apply hd.congr
    filter_upwards [hν] with n hn
    intro z _
    simp only [Pi.sub_apply,Function.comp_apply,hn]
  exact (TubeFrame.uniform_limit (α := α ∘ ν) (β := β ∘ ν) R ho hs hcv
    hK.isBounded hz h₀ hd').congr hr

end
variable {X Y : TopCat.{0}}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (gx : Fundamental.Metric bx)
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
set_option synthInstance.maxSize 65536

open ANNS LaurentFamily

open ANNS.BoxFormStokes


open KT3.Normal MovingChart


open ANNS.ManifoldSimplexCurrents ANNS.ManifoldFormMaps ANNS.ChapterIII
attribute [local instance] testGroup testComplex testReal testFiber tangentFinite


variable [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] (gy : Fundamental.Metric by')
    {V : Submodule ℂ (Space gy)} {η : ℕ → Space gy}
    (lift : V →ₗ[ℂ] HolOne bx) (L : OrthogonalLimit V η)
    (j : NormalCover.chartIndex bx)

omit [T2Space X] in
theorem axis_mixed (w : HolOne bx) :
    letI := bx.charted
    let c := PoleChart.chosen bx j
    ContDiffOn ℝ ∞ (coordinate c (mixed bx w)) c.target := by
  let := bx.charted
  let := bx.real ∞
  intro c z hz
  let x := c.symm z
  let d := bx.coord x
  let g := c.symm.trans d
  have hc := PoleChart.chart_mem bx j
  have hd := IsManifold.subset_maximalAtlas (I := 𝓘(ℝ,H (q+1+1))) (n := ∞)
    ((bx.mem_atlas).mpr (bx.admitted x))
  have hg : z ∈ g.source := ⟨hz,bx.mem x⟩
  have hs := (SmoothChartLocalLp.transition_smooth c d hc hd).contDiffAt
    (g.open_source.mem_nhds hg)
  have hm := (mixed_smooth bx w x).contDiffAt
    (d.open_target.mem_nhds (d.map_source (bx.mem x)))
  refine ((FormPullback.pullback_contDiffAt g (coordinate d (mixed bx w)) hs hm).congr_of_eventuallyEq
    ?_).contDiffWithinAt
  filter_upwards [g.open_source.mem_nhds hg] with y hy
  exact coordinate_transition c d hc hd _ hy

def axisDifference : Space gy × V →ₗ[ℝ] H (q+1+1) → Form (H (q+1+1)) 1 := by
  let := bx.charted
  let c := PoleChart.chosen bx j
  let A : Space gy →ₗ[ℝ] H (q+1+1) → Form (H (q+1+1)) 1 :=
    { toFun := fun p => coordinate c (Projected.connection hi gx gy p)
      map_add' := by
        intro p q
        rw [map_add]
        rfl
      map_smul' := by
        intro r p
        rw [map_smul]
        rfl }
  let A' := (mixed bx).comp (lift.restrictScalars ℝ)
  let B : V →ₗ[ℝ] H (q+1+1) → Form (H (q+1+1)) 1 :=
    { toFun := fun p => coordinate c (A' p)
      map_add' := by
        intro p q
        rw [map_add]
        rfl
      map_smul' := by
        intro r p
        rw [map_smul]
        rfl }
  exact -(B.comp (LinearMap.snd _ _ _)) - A.comp (LinearMap.fst _ _ _)

theorem difference_apply (p : Space gy × V) :
    letI := bx.charted
    axisDifference hi gx gy lift j p =
      -(coordinate (PoleChart.chosen bx j) (mixed bx (lift p.2))) -
        coordinate (PoleChart.chosen bx j) (Projected.connection hi gx gy p.1) := by
  rfl

theorem difference_uniform {K : Set (H (q+1+1))} (hK : IsCompact K)
    (hs : K ⊆ (PoleChart.chosen bx j).target) :
    TendstoUniformlyOn (fun n => axisDifference hi gx gy lift j
      (L.b (L.φ n),L.parameter n)) 0 atTop K := by
  let := bx.charted
  let := KahlerOne.finite gy
  let f : ℕ → Space gy × V := fun n => (L.b (L.φ n), L.parameter n)
  have hf : Tendsto f atTop (𝓝 0) := by
    exact (L.b_zero.comp L.strict.tendsto_atTop).prodMk_nhds L.parameter_limit
  have hp (p : Space gy × V) : ContinuousOn (axisDifference hi gx gy lift j p) K := by
    rw [difference_apply]
    refine ContinuousOn.mono ?_ hs
    refine ContinuousOn.sub (ContinuousOn.neg (axis_mixed j (lift p.2)).continuousOn) ?_
    exact (Projected.connection_smooth hi gx gy p.1 j).continuousOn
  exact compact_linear_zero (g := f) (axisDifference hi gx gy lift j) hK hp hf

theorem axis_uniform (c : ℕ → ℂ) (e : ℕ → H (q+1+1) → ℂ)
    {K U : Set (H (q+1+1))} (ho : IsOpen U)
    (htarget : U ⊆ (PoleChart.chosen bx j).target)
    (hK : IsCompact K) (hs : K ⊆ U) (hcv : Convex ℝ K) {z₀ : H (q+1+1)} (hz : z₀ ∈ K)
    (hc : ∀ n, ‖c n‖ = 1) (hl : Tendsto (fun n => c n * e n z₀) atTop (𝓝 1))
    (he : letI := bx.charted
          ∀ᶠ n in atTop, ∃ T : TubeFrame U
            (coordinate (PoleChart.chosen bx j) (Projected.connection hi gx gy (L.b (L.φ n))))
            (-(coordinate (PoleChart.chosen bx j) (mixed bx (lift (L.parameter n))))),
            EqOn T.ε (e n) K) :
    TendstoUniformlyOn (fun n z => c n * e n z) (fun _ => 1) atTop K := by
  let := bx.charted
  let a := fun n => coordinate (PoleChart.chosen bx j) (Projected.connection hi gx gy (L.b (L.φ n)))
  let d := fun n => -(coordinate (PoleChart.chosen bx j) (mixed bx (lift (L.parameter n))))
  refine frame_tail (α := a) (β := d) c e ho hK hs hcv hz hc hl he ?_
  have hd := difference_uniform hi gx gy lift L j hK (hs.trans htarget)
  apply hd.congr
  exact Eventually.of_forall fun n _ _ => congrFun
    (difference_apply hi gx gy lift j (L.b (L.φ n),L.parameter n)) _

end StepTwo
end
end KT3.SerreRestriction
#print axioms KT3.SerreRestriction.StepTwo.compact_linear_zero
#print axioms KT3.SerreRestriction.StepTwo.frame_tail
#print axioms KT3.SerreRestriction.StepTwo.axis_mixed
#print axioms KT3.SerreRestriction.StepTwo.axis_uniform
