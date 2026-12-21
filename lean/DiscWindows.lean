import LaurentFormLimits

/-! # Filling the transverse coordinate discs in an adapted chart

A closed vertical fibre through the point of interest fits in the coordinate
range. The tube lemma keeps the same radius over nearby tangential coordinates.
The parameters may then be taken to be the compact set itself. -/
open CategoryTheory TopologicalSpace Filter Metric
open scoped Topology Classical ContDiff
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion

namespace KT3.LaurentFamily.AdaptedLaurent
open Set ComplexGeometry
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Y : TopCat.{0}} {J Q : Type} {O : J → Opens Y}
    {A : ComplexGeometry.Atlas Y} {F : LaurentFamily A O Q}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : AdaptedLaurent F E)

/-- The last complex coordinate is the chosen defining function. -/
structure Coordinates (j : J) (x : E) where
  n : ℕ
  chart : OpenPartialHomeomorph E (PolydiscSpace n × ℂ)
  mem : x ∈ chart.source
  sub : chart.source ⊆ D.U
  hol : AnalyticOnNhd ℂ (D.z ∘ chart.symm) chart.target
  last : ∀ y ∈ chart.source, D.w j (D.z y) = (chart y).2
  punctured : ∀ y ∈ chart.source, D.w j (D.z y) ≠ 0 → y ∈ D.V

/-- The fibre must reach the divisor even when the given point lies off it. -/
structure Transverse (j : J) (x : E) extends D.Coordinates j x where
  radius : ℝ
  lt : ‖(chart x).2‖ < radius
  vertical : ∀ w : ℂ, ‖w‖ ≤ radius → ((chart x).1,w) ∈ chart.target

variable {D} {j : J} {x : E}

theorem Coordinates.on_axis (C : D.Coordinates j x) (h : D.w j (D.z x) = 0) :
    Nonempty (D.Transverse j x) := by
  have hx := C.chart.map_source C.mem
  have h0 : ((C.chart x).1,(0 : ℂ)) ∈ C.chart.target := by
    rw [← h,C.last x C.mem]
    exact hx
  have hc : Continuous (fun w : ℂ => ((C.chart x).1,w)) := continuous_const.prodMk continuous_id
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hc.continuousAt.preimage_mem_nhds (C.chart.open_target.mem_nhds h0))
  exact ⟨⟨C,r,by rw [← C.last x C.mem,h,norm_zero]; exact hr,
    fun _ hw => hs (mem_closedBall_zero_iff.mpr hw)⟩⟩

namespace Transverse

variable (C : D.Transverse j x)

def good (y : E) : Prop :=
  y ∈ C.chart.source ∧ ‖(C.chart y).2‖ ≤ C.radius ∧
    ∀ w : ℂ, ‖w‖ ≤ C.radius → ((C.chart y).1,w) ∈ C.chart.target

theorem near : ∀ᶠ y in 𝓝 x, C.good y := by
  have ht : { (C.chart x).1 } ×ˢ closedBall (0 : ℂ) C.radius ⊆ C.chart.target := by
    rintro ⟨u,w⟩ ⟨hu,hw⟩
    change u = _ at hu
    subst u
    exact C.vertical w (mem_closedBall_zero_iff.mp hw)
  obtain ⟨U,V,hU,_,hu,hv,hUV⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_closedBall _ _) C.chart.open_target ht
  have hc := C.chart.continuousAt C.mem
  filter_upwards [C.chart.open_source.mem_nhds C.mem,
    hc.fst.preimage_mem_nhds (hU.mem_nhds (hu (mem_singleton _))),
    hc.snd.norm.eventually (gt_mem_nhds C.lt)] with y hy h' h''
  exact ⟨hy,le_of_lt h'',fun w hw => hUV ⟨h',hv (mem_closedBall_zero_iff.mpr hw)⟩⟩

theorem cover {K : Set E} (hK : IsCompact K) (hs : ∀ y ∈ K, C.good y) :
    D.DiscCover j K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let c := C.chart
  let d := fun (y : K) (w : ℂ) => c.symm ((c y).1,w)
  have ht (y : K) {w : ℂ} (hw : ‖w‖ ≤ C.radius) :
      ((c y).1,w) ∈ c.target := (hs y y.property).2.2 w hw
  have hp (y : K) {w : ℂ} (hw : ‖w‖ ≤ C.radius) : D.w j (D.z (d y w)) = w := by
    rw [C.last _ (c.map_target (ht y hw))]
    exact congrArg Prod.snd (c.right_inv (ht y hw))
  have hpos := (norm_nonneg _).trans_lt C.lt
  let P : D.Discs j K := {
    radius := C.radius
    positive := hpos
    disc := d
    inside := fun y _ hw => C.sub (c.map_target (ht y hw))
    hol := by
      intro y w hw
      exact (C.hol _ (ht y (mem_closedBall_zero_iff.mp hw))).comp
        (f := fun t : ℂ => ((c y).1,t)) (analyticAt_const.prod analyticAt_id)
    edge := by
      intro y w hw
      refine C.punctured _ (c.map_target (ht y hw.le)) ?_
      rw [hp y hw.le]
      exact norm_pos_iff.mp (hw.symm ▸ hpos)
    continuous := by
      rintro ⟨y,w⟩ hy
      have hc : ContinuousAt (fun a : K × ℂ => ((c a.1).1,a.2)) (y,w) :=
        ((c.continuousAt (hs y y.property).1).comp (f := fun a : K × ℂ => a.1.val)
          ((continuous_subtypeVal.comp continuous_fst).continuousAt (x := (y,w)))).fst.prodMk
          continuous_snd.continuousAt
      exact ((c.continuousAt_symm (ht y (mem_sphere_zero_iff_norm.mp hy.2).le)).comp
        (f := fun a : K × ℂ => ((c a.1).1,a.2)) hc).continuousWithinAt
    parameter := fun y _ hw => hp y hw.le }
  refine ⟨K,inferInstance,inferInstance,P,?_⟩
  intro y hy
  exact ⟨⟨y,hy⟩,(c y).2,(hs y hy).2.1,c.left_inv (hs y hy).1⟩

end Transverse

variable (D) in
theorem disc_neighborhood (h : ∀ j ∈ D.active, Nonempty (D.Transverse j x)) :
    ∃ S ∈ 𝓝 x, ∀ K ⊆ S, IsCompact K → ∀ j ∈ D.active, D.DiscCover j K := by
  let C (j : ↥D.active) := Classical.choice (h j j.property)
  refine ⟨{y | ∀ j, (C j).good y},Filter.eventually_all.mpr (fun j => (C j).near),?_⟩
  intro K hs hK j hj
  exact (C ⟨j,hj⟩).cover hK (fun _ hy => hs hy _)

end
end KT3.LaurentFamily.AdaptedLaurent

#print axioms KT3.LaurentFamily.AdaptedLaurent.Coordinates.on_axis
#print axioms KT3.LaurentFamily.AdaptedLaurent.disc_neighborhood
