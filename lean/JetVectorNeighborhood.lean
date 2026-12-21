import JetVectorType

/-! # From fiberwise inversion to a single open neighborhood of the patch -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle Hardy FiberExpansion
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open AnalyticGeometry.Potentials.FlatLines
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.VectorJet
noncomputable section
open KT3.JetEquations
variable {Y : TopCat.{0}} {J ι : Type} [Fintype ι] [Nonempty ι]
    {U : J → Opens Y} {A : Atlas Y} {N : Edges U Torus} {j k : J} {p : Y}
    {m d : ℕ}

variable {V : Opens Y} {u v : PatchMap ι Y}

omit [Nonempty ι] in
theorem fiber_identity (h : Regular A u p)
    (he : ∀ᶠ y in 𝓝 p, ∀ᶠ z in 𝓝 (0 : ι → ℂ), u y z = z) :
    ∀ᶠ q : Y × (ι → ℂ) in 𝓝 (p,0), u q.1 q.2 = q.2 := by
  let c := (A.chart p).e
  have hg : AnalyticAt ℂ (localMap A p u) (c p,0) := h
  have ht : Tendsto (fun q : Y × (ι → ℂ) => (c q.1,q.2)) (𝓝 (p,0)) (𝓝 (c p,0)) :=
    ((c.continuousAt (A.mem p)).tendsto.comp continuousAt_fst.tendsto).prodMk_nhds
      continuousAt_snd.tendsto
  obtain ⟨S,hs,T,hr,hst⟩ := mem_nhds_prod_iff.mp (ht.eventually hg.eventually_analyticAt)
  obtain ⟨r,hr',hT⟩ := Metric.mem_nhds_iff.mp hr
  have hz : Metric.ball (0 : ι → ℂ) r ∈ 𝓝 (0 : ι → ℂ) := Metric.ball_mem_nhds _ hr'
  filter_upwards [continuousAt_fst.eventually he,continuousAt_fst.eventually hs,
    continuousAt_fst.eventually (c.open_source.eventually_mem (A.mem p)),
    continuousAt_snd.eventually hz] with q eq hq hq' hq''
  have ha : AnalyticOnNhd ℂ (u q.1) (Metric.ball 0 r) := by
    intro z hzz
    have h1 : AnalyticAt ℂ (localMap A p u) (c q.1,z) := hst (a := (q.1,z)) ⟨hq,hT hzz⟩
    have h2 := h1.comp_of_eq (f := fun w : ι → ℂ => (c q.1,w))
      (analyticAt_const.prod analyticAt_id) rfl
    change AnalyticAt ℂ (fun w => u (c.symm (c q.1)) w) z at h2
    rw [c.left_inv hq'] at h2
    exact h2
  exact ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
    (convex_ball (0 : ι → ℂ) r).isPreconnected (Metric.mem_ball_self hr') eq hq''

omit [Nonempty ι] in
theorem patch_identity (hu : Tangent A V u) (hv : Tangent A V v) (hp : p ∈ V)
    (he : ∀ p, p ∈ V → ∀ᶠ z in 𝓝 (0 : ι → ℂ), u p (v p z) = z) :
    ∀ᶠ q : Y × (ι → ℂ) in 𝓝 (p,0), u q.1 (v q.1 q.2) = q.2 := by
  apply fiber_identity (A := A) (p := p) (u := fun y z => u y (v y z)) _
    ((V.isOpen.eventually_mem hp).mono fun y hy => he y hy)
  let c := (A.chart p).e
  have ha : AnalyticAt ℂ (localMap A p u) (c p,0) := (hu p hp).1
  have hb : AnalyticAt ℂ (localMap A p v) (c p,0) := (hv p hp).1
  exact ha.comp_of_eq (analyticAt_fst.prod hb) (by
    dsimp only [localMap]
    rw [c.left_inv (A.mem p),(hv p hp).2.1])

end
end KT3.VectorJet
#print axioms KT3.VectorJet.fiber_identity
#print axioms KT3.VectorJet.patch_identity
