import RealPotentialCharts

/-! # Convex charts on the base and finite subordinate refinements -/

namespace KT3.LaurentFamily.Potential
open CategoryTheory Filter Topology TopologicalSpace Bundle
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry HolBundle
open ANNS.ManifoldExteriorDerivative ANNS.ChartScalarReconstruction
open StructureDual SerreTube
open scoped Topology Classical ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 65536

open Step2Flat Set
open scoped ComplexConjugate

open KahlerOne
variable {Y : TopCat.{0}} [T2Space Y] [CompactSpace Y] {A : Atlas Y} {q : ℕ}
    {b : A.Pure (q+1)} (g : Fundamental.Metric b) (η : Space g)
    {J : Type} {O : J → Opens Y}

omit [CompactSpace Y] [T2Space Y] in
theorem Chart.connected {U : Opens Y} (h : Chart b U) : IsConnected (U : Set Y) := by
  obtain ⟨p,hp,hv,hn⟩ := h
  have hs : b.coord p '' (U : Set Y) ⊆ (b.coord p).target :=
    image_subset_iff.mpr (fun _ hu => (b.coord p).map_source (hp hu))
  have hc := hv.isPreconnected.image _ ((b.coord p).continuousOn_symm.mono hs)
  rw [show (b.coord p).symm '' (b.coord p '' (U : Set Y)) = (U : Set Y) from
    (b.coord p).symm_image_image_of_subset_source hp] at hc
  exact ⟨hn,hc⟩

theorem chart_around (b : A.Pure (q+1)) {U : Opens Y} {x : Y} (hx : x ∈ U) :
    ∃ W : Opens Y, x ∈ W ∧ closure (W : Set Y) ⊆ (U : Set Y) ∧ Chart b W := by
  obtain ⟨K,hK,hc,hs⟩ := exists_mem_nhds_isClosed_subset (U.isOpen.mem_nhds hx)
  let d := b.coord x
  have hm : x ∈ d.source := b.mem x
  have h0 : d.symm ⁻¹' K ∈ 𝓝 (d x) :=
    (d.continuousAt_symm (d.map_source hm)).preimage_mem_nhds (by rwa [d.left_inv hm])
  obtain ⟨r,hr,ht⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (d.open_target.mem_nhds (d.map_source hm)) h0)
  let S := Metric.ball (d x) r
  have hS : S ⊆ d.symm.source := ht.trans inter_subset_left
  let W : Opens Y := ⟨d.symm '' S,d.symm.isOpen_image_of_subset_source Metric.isOpen_ball hS⟩
  have hw : x ∈ W := ⟨d x,Metric.mem_ball_self hr,d.left_inv hm⟩
  have hw' : (W : Set Y) ⊆ K := image_subset_iff.mpr (ht.trans inter_subset_right)
  refine ⟨W,hw,(closure_minimal hw' hc).trans hs,x,?_,?_,x,hw⟩
  · exact image_subset_iff.mpr (fun _ hz => d.map_target (hS hz))
  · change Convex ℝ (d.symm.symm '' (d.symm '' S))
    rw [show d.symm.symm '' (d.symm '' S) = S from d.symm.symm_image_image_of_subset_source hS]
    exact convex_ball _ _

theorem finite_refinement (b : A.Pure (q+1)) (hu : iSup O = ⊤) :
    ∃ (n : ℕ) (V : Fin n → Opens Y) (ι : Fin n → J), iSup V = ⊤ ∧
      (∀ l, closure (V l : Set Y) ⊆ (O (ι l) : Set Y)) ∧ ∀ l, Chart b (V l) := by
  have h (x : Y) : ∃ j, x ∈ O j := Opens.mem_iSup.mp (by rw [hu]; trivial)
  choose j hj using h
  choose W hw hs hc using fun x => chart_around b (hj x)
  obtain ⟨s,hs'⟩ := isCompact_univ.elim_finite_subcover (fun x => (W x : Set Y))
    (fun x => (W x).isOpen) (fun x _ => mem_iUnion.mpr ⟨x,hw x⟩)
  let e := Fintype.equivFin ↥s
  refine ⟨Fintype.card ↥s,fun l => W (e.symm l).val,fun l => j (e.symm l).val,?_,
    fun l => hs _,fun l => hc _⟩
  apply top_unique
  intro x _
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hs' (mem_univ x))
  obtain ⟨hm,hx⟩ := mem_iUnion.mp hy
  exact Opens.mem_iSup.mpr ⟨e ⟨y,hm⟩,by rw [e.symm_apply_apply]; exact hx⟩

theorem exists_on_subsets (hg : g.Kahler)
    (h : ∀ j, ∃ U : Opens Y, (O j : Set Y) ⊆ (U : Set Y) ∧ Chart b U) :
    ∃ D : Potential O, Differential g η D := by
  choose U hs hc using h
  choose p hp using fun j => local_exists g η hg (hc j)
  have hf (j) : Local g η (O j) (p j) := fun t y hy => hp j t y (hs j hy)
  exact ⟨⟨p,fun i j => (hf i).difference (hf j)⟩,hf⟩

end
end KT3.LaurentFamily.Potential
#print axioms KT3.LaurentFamily.Potential.Chart.connected
#print axioms KT3.LaurentFamily.Potential.chart_around
#print axioms KT3.LaurentFamily.Potential.finite_refinement
#print axioms KT3.LaurentFamily.Potential.exists_on_subsets
