import MovingChart

/-! # The local equation and its real differential in an adapted chart -/

namespace KT3.SerreRestriction.MovingChart
open CategoryTheory Filter Topology TopologicalSpace
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ScalarExteriorProduct ANNS.ChartTangentMaps
open IdealSequence
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}}
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} (hi : ClosedEmbedding.Presentation i)
    (Q : ResidueStalks.Patch i bx by') {x : X} {y : Y}

theorem equation_zero (hy : i.val.base y ∈ Q.U) :
    Atlas.extend (eqn Q.a) (i.val.base y) = 0 :=
  IdealSequence.zero y hy Q.a

include hi in
theorem equation_ne (hx : x ∈ Q.U) (ho : x ∉ Set.range i.val.base) :
    Atlas.extend (eqn Q.a) x ≠ 0 :=
  IdealSequence.eqn_ne hi Q.a hx ho

variable [CompactSpace X] (j : letI := bx.charted; (centers bx).Index)

theorem hasFDerivAt (hx : x ∈ domain Q j) :
    letI := bx.charted
    let c := (centers bx).chart j
    HasFDerivAt (Atlas.extend (eqn Q.a) ∘ c.symm)
      (oneToLinear (Q.differential x (linear Q j x))) (c x) := by
  let := bx.charted
  let := bx.real ∞
  let c := (centers bx).chart j
  let d := bx.coord Q.q
  let f := Atlas.extend (eqn Q.a)
  have hc : x ∈ c.source := hx.1
  have hd : x ∈ d.source := Q.sourceX hx.2
  have he : c.symm (c x) = x := c.left_inv hc
  have hz : c x ∈ (c.symm.trans d).source :=
    ⟨c.map_source hc,show c.symm (c x) ∈ d.source from Set.mem_of_eq_of_mem he hd⟩
  have ha : d ∈ IsManifold.maximalAtlas 𝓘(ℝ,H (q+1+1)) ∞ X :=
    IsManifold.subset_maximalAtlas ((bx.mem_atlas).mpr (bx.admitted Q.q))
  have ht := ANNS.SmoothChartLocalLp.transition_smooth c d
    ((centers bx).modelCover.chart_smooth j) ha
  have ht' : HasFDerivAt (d ∘ c.symm) (linear Q j x).toContinuousLinearMap (c x) := by
    rw [linear,dite_eq_left hx,
      ← changeEquiv_eq c d ((centers bx).modelCover.chart_smooth j) ha (c.map_source hc) hz.2]
    exact ((ht.contDiffAt ((c.symm.trans d).open_source.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
  have hf : HasFDerivAt (f ∘ d.symm) ((Q.gradient x).restrictScalars ℝ)
      ((d ∘ c.symm) (c x)) := by
    rw [Function.comp_apply,he]
    exact (((Atlas.good_iff (bx.admitted Q.q) hd).mp
      (Atlas.extend_good (eqn Q.a) hx.2)).differentiableAt.hasFDerivAt).restrictScalars ℝ
  have hg : ((Q.gradient x).restrictScalars ℝ).comp (linear Q j x).toContinuousLinearMap =
      oneToLinear (Q.differential x (linear Q j x)) :=
    ContinuousLinearMap.ext fun v => (Q.differential_apply (linear Q j x) v).symm
  have H := hf.comp (c x) ht'
  rw [hg] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [(c.symm.trans d).open_source.mem_nhds hz] with z h
  exact congrArg f (d.left_inv h.2).symm

/-- Along a normal disk only the derivative in its integration chart is needed. -/
theorem hasFDerivAt_along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → X} {p : E} {L : E →L[ℝ] H (q+1+1)}
    (hp : f p ∈ domain Q j) (hf : ContinuousAt f p)
    (hd : letI := bx.charted
          HasFDerivAt ((centers bx).chart j ∘ f) L p) :
    HasFDerivAt (Atlas.extend (eqn Q.a) ∘ f)
      ((oneToLinear (Q.differential (f p) (linear Q j (f p)))).comp L) p := by
  let := bx.charted
  let c := (centers bx).chart j
  have he : HasFDerivAt (Atlas.extend (eqn Q.a) ∘ c.symm)
      (oneToLinear (Q.differential (f p) (linear Q j (f p)))) ((c ∘ f) p) :=
    hasFDerivAt Q j hp
  apply (he.comp p hd).congr_of_eventuallyEq
  filter_upwards [hf.eventually (c.open_source.eventually_mem hp.1)] with y hy
  exact congrArg (Atlas.extend (eqn Q.a)) (c.left_inv hy).symm

end
end KT3.SerreRestriction.MovingChart

#print axioms KT3.SerreRestriction.MovingChart.equation_zero
#print axioms KT3.SerreRestriction.MovingChart.equation_ne
#print axioms KT3.SerreRestriction.MovingChart.hasFDerivAt
#print axioms KT3.SerreRestriction.MovingChart.hasFDerivAt_along
