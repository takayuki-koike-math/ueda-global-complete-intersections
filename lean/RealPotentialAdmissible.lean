import RealPotentialSegment
import RealPotentialCharts

/-! # Real potentials on arbitrary convex chart domains

The chart need not be the one selected at a point by the given atlas.
The closed holomorphic form is integrated after a smooth change of chart. -/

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

def Admissible (b : A.Pure (q+1)) (U : Opens Y) : Prop :=
  letI := b.charted
  ∃ c : OpenPartialHomeomorph Y (H (q+1)),
    c ∈ IsManifold.maximalAtlas 𝓘(ℝ,H (q+1)) ∞ Y ∧
    (U : Set Y) ⊆ c.source ∧ Convex ℝ (c '' (U : Set Y)) ∧ (U : Set Y).Nonempty

omit [CompactSpace Y] [T2Space Y] in
theorem Chart.admissible {U : Opens Y} (h : Chart b U) : Admissible b U := by
  let := b.charted
  obtain ⟨p,hp⟩ := h
  exact ⟨b.coord p,ScalarSection.smooth_coord b p,hp⟩

omit [CompactSpace Y] [T2Space Y] in
theorem Admissible.connected {U : Opens Y} (h : Admissible b U) : IsConnected (U : Set Y) := by
  let := b.charted
  obtain ⟨d,_,hp,hv,hn⟩ := h
  have hs : d '' (U : Set Y) ⊆ d.target :=
    image_subset_iff.mpr (fun _ hu => d.map_source (hp hu))
  have hc := hv.isPreconnected.image _ (d.continuousOn_symm.mono hs)
  rw [show d.symm '' (d '' (U : Set Y)) = (U : Set Y) from
    d.symm_image_image_of_subset_source hp] at hc
  exact ⟨hn,hc⟩

theorem smooth_change (hg : g.Kahler)
    (c : OpenPartialHomeomorph Y (H (q+1)))
    (hc : letI := b.charted; c ∈ IsManifold.maximalAtlas 𝓘(ℝ,H (q+1)) ∞ Y)
    {x : H (q+1)} (hx : x ∈ c.target) :
    letI := b.charted
    let α := coordinate c (ScalarSection.realize b (cycle b (holomorphic g η)).val)
    ContDiffAt ℝ ∞ α x ∧ extDeriv α x = 0 ∧
      ∀ w : Fin 1 → H (q+1), coordinate c (mixedSpace g η) x w = conj (α x w) - α x w := by
  let := b.charted
  let := b.real ∞
  intro α
  let y := c.symm x
  let d := b.coord y
  let φ := c.symm.trans d
  let v := holomorphic g η
  let β := ScalarSection.realize b (cycle b v).val
  have hd := ScalarSection.smooth_coord b y
  have hx' : x ∈ φ.source := ⟨hx,b.mem y⟩
  have hy : φ x ∈ d.target := d.map_source (b.mem y)
  have hφ := (SmoothChartLocalLp.transition_smooth c d hc hd).contDiffAt
    (φ.open_source.mem_nhds hx')
  have ht : ContDiffAt ℝ ∞ (coordinate d β) (φ x) :=
    (ScalarSection.smooth b (cycle b v).val y).contDiffAt (d.open_target.mem_nhds hy)
  refine ⟨?_,?_,?_⟩
  · refine (FormPullback.pullback_contDiffAt φ (coordinate d β) hφ ht).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hx'] with z hz
    exact coordinate_transition c d hc hd _ hz
  · change extDeriv (coordinate c β) x = 0
    rw [extDeriv_coordinate_transition c d hc hd β hx' (ht.differentiableAt (by simp)),
      show extDeriv (coordinate d β) (c.symm.trans d x) = 0 from holCoord_closed v y hy g hg]
    rfl
  · intro w
    change coordinate c (mixed b v) x w = conj (coordinate c β x w) - coordinate c β x w
    rw [coordinate_transition c d hc hd (mixed b v) hx',coordinate_transition c d hc hd β hx']
    exact (holCoord_value v y hy (fderiv ℝ φ x ∘ w) 1).2

theorem local_admissible (hg : g.Kahler) {U : Opens Y} (h : Admissible b U) :
    ∃ f : Y → ℝ, Local g η U f := by
  let := b.charted
  let := b.real ∞
  obtain ⟨d,he,hp,hv,z,hz⟩ := h
  have ho : IsOpen (d '' (U : Set Y)) := d.isOpen_image_of_subset_source U.isOpen hp
  have hs : d '' (U : Set Y) ⊆ d.target := image_subset_iff.mpr (fun _ hu => d.map_source (hp hu))
  let α := coordinate d (ScalarSection.realize b (cycle b (holomorphic g η)).val)
  have hα : ContDiffOn ℝ ∞ α (d '' (U : Set Y)) :=
    fun _ hy => (smooth_change g η hg d he (hs hy)).1.contDiffWithinAt
  obtain ⟨f,_,hf,hf'⟩ := ConvexPrimitive.real_turns ho hv hα
    (fun _ hy => (smooth_change g η hg d he (hs hy)).2.1) (mem_image_of_mem d hz)
  have hd : ∀ y ∈ d '' (U : Set Y), dc (fun x => HodgeGauge.factor * (f x : ℂ)) y =
      coordinate d (mixedSpace g η) y := by
    intro y hy
    ext w
    exact (hf' y hy w).trans ((smooth_change g η hg d he (hs hy)).2.2 w).symm
  refine ⟨f ∘ d,?_⟩
  intro t y hy ht
  let c := b.coord t
  let φ := c.symm.trans d
  have hc := ScalarSection.smooth_coord b t
  have hφ : c y ∈ φ.source := ⟨c.map_source ht,by change c.symm (c y) ∈ d.source; rw [c.left_inv ht]; exact hp hy⟩
  have hφ' := (SmoothChartLocalLp.transition_smooth c d hc he).contDiffAt
    (φ.open_source.mem_nhds hφ)
  have hm : φ (c y) ∈ d '' (U : Set Y) := by
    change d (c.symm (c y)) ∈ _
    rw [c.left_inv ht]
    exact mem_image_of_mem d hy
  have ha := hf.contDiffAt (ho.mem_nhds hm)
  refine ⟨ha.comp _ hφ',?_⟩
  change dc ((fun w => HodgeGauge.factor * (f w : ℂ)) ∘ φ) (c y) =
    coordinate c (mixedSpace g η) (c y)
  rw [dc_pull (hφ'.differentiableAt (by simp)) ((scaled_smooth ha).differentiableAt (by simp)),
    hd _ hm,coordinate_transition c d hc he _ hφ]


theorem exists_admissible (hg : g.Kahler) (c : ∀ j, Admissible b (O j)) :
    ∃ D : Potential O, Differential g η D := by
  choose p hp using fun j => local_admissible g η hg (c j)
  exact ⟨⟨p,fun i j => (hp i).difference (hp j)⟩,hp⟩

end
end KT3.LaurentFamily.Potential

#print axioms KT3.LaurentFamily.Potential.Chart.admissible
#print axioms KT3.LaurentFamily.Potential.Admissible.connected
#print axioms KT3.LaurentFamily.Potential.smooth_change
#print axioms KT3.LaurentFamily.Potential.local_admissible
#print axioms KT3.LaurentFamily.Potential.exists_admissible
