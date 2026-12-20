import PanelEvaluation
import PatchProjection

/-! # Horizontal derivative of a normal panel along the zero section -/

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
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}}
    [CompactSpace X] [T2Space X] [CompactSpace Y] [ConnectedSpace Y]
    {AX : Atlas X} {A : Atlas Y} {q : ℕ}
    {bx : AX.Pure (q+1+1)} {by' : A.Pure (q+1)}
    {i : A.object ⟶ AX.object} {hi : ClosedEmbedding.Presentation i}
    {gx : Fundamental.Metric bx}
open ANNS.NormalTube ANNS.ChapterIII.ComplexTangent
open ANNS LaurentFamily KT3.Normal MovingChart Set Function

namespace NormalCover
variable (F : NormalCover hi gx by') (k : Fin F.count)
    (Q : ResidueStalks.Patch i bx by') (j : letI := bx.charted; (centers bx).Index)

open ANNS.ChartTangentMaps

/-- The derivative along the zero section is the differential of the inclusion.
The chart used on the panel and the chart of the residue patch may differ. -/
theorem horizontal_change (y : Y) (hk : y ∈ F.S k) (hm : i.val.base y ∈ domain Q j)
    (v : H (q+1)) :
    let e := by'.coord (F.point k)
    let d := by'.coord Q.p
    let L := linear Q j (i.val.base y)
    let M := ContinuousLinearEquiv.refl ℝ (H (q+1))
    fderiv ℝ (F.chartMap k j) (e y,0) (v,0) =
      Q.directions hm.2 L M (fderiv ℝ (d ∘ e.symm) (e y) v) := by
  let := by'.charted
  let := bx.charted
  let := bx.real ∞
  let := by'.real ∞
  intro e d L M
  let c := (centers bx).chart j
  let b := bx.coord Q.q
  let f : Y → X := i.val.base
  have hye : y ∈ e.source := (F.oriented k).sub hk
  have hyd : y ∈ d.source := Q.domain hm.2
  have hxc : f y ∈ c.source := hm.1
  have hxb : f y ∈ b.source := Q.sourceX hm.2
  have hm' : (F.V k).exponentialMap (y,0) ∈ c.source := by
    rw [AngularFrame.exponentialMap_zero]
    exact hxc
  have hs := (F.chartMap_smooth k j y 0 hk (norm_zero.trans_lt F.pos) hm').differentiableAt
    (by simp)
  have hl : HasFDerivAt (b ∘ c.symm) L.toContinuousLinearMap (c (f y)) := by
    have he := c.left_inv hxc
    have hz : c (f y) ∈ (c.symm.trans b).source :=
      ⟨c.map_source hxc,show c.symm (c (f y)) ∈ b.source from Set.mem_of_eq_of_mem he hxb⟩
    have ha : b ∈ IsManifold.maximalAtlas 𝓘(ℝ,H (q+1+1)) ∞ X :=
      IsManifold.subset_maximalAtlas ((bx.mem_atlas).mpr (bx.admitted Q.q))
    have ht := ANNS.SmoothChartLocalLp.transition_smooth c b
      ((centers bx).modelCover.chart_smooth j) ha
    unfold L
    rw [linear,dite_eq_left hm,
      ← changeEquiv_eq c b ((centers bx).modelCover.chart_smooth j) ha (c.map_source hxc) hz.2]
    exact ((ht.contDiffAt ((c.symm.trans b).open_source.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt
  have he : DifferentiableAt ℝ (d ∘ e.symm) (e y) :=
    by'.coord_differentiableAt by' (p := id) hye hyd contMDiffAt_id
  have hdf : ContinuousAt f y ∧ AnalyticAt ℂ (b ∘ f ∘ d.symm) (d y) :=
    (Atlas.coordinates (by'.admitted Q.p) (bx.admitted Q.q) hyd hxb).mp
      ((embedded hi).immersion.regular y)
  let g := fun t : H (q+1) => (t,(0:ℂ))
  have hzero (t) : F.chartMap k j (g t) = c (f (e.symm t)) := by
    simp only [g,chartMap,AngularFrame.exponentialMap_zero]
    rfl
  have hv : HasFDerivAt g (ContinuousLinearMap.inl ℝ (H (q+1)) ℂ) (e y) :=
    (ContinuousLinearMap.inl ℝ (H (q+1)) ℂ).hasFDerivAt
  have hls : HasFDerivAt (b ∘ c.symm) L.toContinuousLinearMap
      (F.chartMap k j (g (e y))) := by
    rw [hzero,e.left_inv hye]
    exact hl
  have H1 := hls.comp (e y) (hs.hasFDerivAt.comp (e y) hv)
  let T := fderiv ℂ (b ∘ f ∘ d.symm) (d y)
  have hds : HasFDerivAt (b ∘ f ∘ d.symm) (T.restrictScalars ℝ) ((d ∘ e.symm) (e y)) := by
    rw [Function.comp_apply,e.left_inv hye]
    exact hdf.2.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have H2 := hds.comp (e y) he.hasFDerivAt
  have heq : (b ∘ c.symm) ∘ F.chartMap k j ∘ g =ᶠ[𝓝 (e y)] (b ∘ f ∘ d.symm) ∘ d ∘ e.symm := by
    have hy0 : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
      simpa only [e.left_inv hye] using (e.continuousAt_symm (e.map_source hye)).tendsto
    filter_upwards [hy0.eventually (d.open_source.eventually_mem hyd),
      (hdf.1.tendsto.comp hy0).eventually (c.open_source.eventually_mem hxc)] with t ht he'
    change f (e.symm t) ∈ c.source at he'
    simp only [Function.comp_apply,hzero,d.left_inv ht,c.left_inv he']
  have h1 := DFunLike.congr_fun (H1.unique (H2.congr_of_eventuallyEq heq)) v
  apply L.injective
  have h2 : L (Q.directions hm.2 L M (fderiv ℝ (d ∘ e.symm) (e y) v)) =
      T (fderiv ℝ (d ∘ e.symm) (e y) v) :=
    DisplayRead.tangent_apply i (Q.D hm.2 M) (Q.J hm.2 L) _
  exact h1.trans h2.symm

end NormalCover

open LaurentFamily.Transverse
variable [SecondCountableTopology X] {y : Y}
    (Q : ResidueStalks.Patch i bx by') (hy : i.val.base y ∈ Q.U)
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (L : E ≃L[ℝ] H (q+1+1)) (M : B ≃L[ℝ] H (q+1))
    (gy : Fundamental.Metric by') (a : PoleForm hi bx by') (u : HolOne bx)

omit [CompactSpace X] [CompactSpace Y] in
/-- Restrict the divided coefficient and the conjugate test form separately.
Evaluating their product on the normalized real frame gives the Serre density. -/
theorem patch_serre_density :
    wedge (Q.divided hi (i.val.base y) L a) (Q.ambientAnti (i.val.base y) L u)
      (Q.directions hy L M ∘ (Q.D hy M).scalarFrame.normalized gy) =
    Serre.Excision.density (E := line A) gy
      (antiForm by' (KahlerOne.sections i bx by' u)) (trace hi a) y := by
  let D := Q.D hy M
  let J := Q.J hy L
  let W := Q.directions hy L M
  let v := antiForm by' (KahlerOne.sections i bx by' u)
  have hd : (Q.divided hi (i.val.base y) L a).compContinuousLinearMap W =
      D.scalarFrame.dual (trace hi a) := by
    ext w
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,Q.at_center hi hy L]
    exact Q.quotient_on_tangents hi hy L M a w
  have ht : (Q.ambientAnti (i.val.base y) L u).compContinuousLinearMap W =
      D.scalarFrame.anti v :=
    DisplayRead.test_restrict i D J bx by' u
  rw [← D.scalarFrame.density gy v (trace hi a),← D.scalarFrame.normalized_apply]
  exact congrArg (fun t : Form B (2*(q+1)) => t (D.scalarFrame.normalized gy))
    ((wedge_pullback W (Q.divided hi (i.val.base y) L a) (Q.ambientAnti (i.val.base y) L u)).symm.trans
      (by rw [hd,ht]))

end
end KT3.SerreRestriction

#print axioms KT3.SerreRestriction.NormalCover.horizontal_change
#print axioms KT3.SerreRestriction.patch_serre_density