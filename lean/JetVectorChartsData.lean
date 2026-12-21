import JetVectorCharts

/-! # Constructing the estimates on the changes from their chart formulas -/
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
variable {Y : TopCat.{0}} {J ι : Type} [Fintype ι]
    {U : J → Opens Y} {A : Atlas Y} {N : Edges U Torus} {j k : J} {p : Y}
    {m d : ℕ}



/-- On a product-chart overlap one knows the actual change of coordinates,
its restriction to the zero section and its derivative in the fiber.
The base component lies in the chosen chart near the point. -/
structure HolomorphicCoordinates (A : Atlas Y) (N : Edges U Torus) (ι : Type) [Fintype ι] where
  base : J → J → Y × (ι → ℂ) → Y
  normal : J → J → Y × (ι → ℂ) → (ι → ℂ)
  base_zero : ∀ j k p, p ∈ U j → p ∈ U k → base j k (p,0) = p
  normal_zero : ∀ j k p, p ∈ U j → p ∈ U k → normal j k (p,0) = 0
  in_chart : ∀ j k p, p ∈ U j → p ∈ U k →
    ∀ᶠ q in 𝓝 (p,0), base j k q ∈ (A.chart p).e.source
  analytic : ∀ j k p, p ∈ U j → p ∈ U k →
    AnalyticAt ℂ (chartChange A p (base j k) (normal j k)) ((A.chart p).e p,0)
  derivative : ∀ j k p, p ∈ U j → p ∈ U k →
    HasFDerivAt (fun v => normal j k (p,v))
      ((transition N j k p)⁻¹ • ContinuousLinearMap.id ℂ (ι → ℂ)) 0

namespace HolomorphicCoordinates
variable (D : HolomorphicCoordinates A N ι)

theorem along (hj : p ∈ U j) (hk : p ∈ U k) :
    Tendsto (fun q => (D.base j k q,D.normal j k q)) (𝓝 (p,0)) (𝓝 (p,0)) := by
  let c := (A.chart p).e
  let T := chartChange A p (D.base j k) (D.normal j k)
  have hp : p ∈ c.source := A.mem p
  have he : T (c p,0) = (c p,0) := by
    simp only [T,chartChange,c,c.left_inv hp,D.base_zero j k p hj hk,D.normal_zero j k p hj hk]
  have hh : Tendsto T (𝓝 (c p,0)) (𝓝 (c p,0)) := by
    have ha : AnalyticAt ℂ T (c p,0) := D.analytic j k p hj hk
    simpa only [he] using ha.continuousAt.tendsto
  have hi : Tendsto (fun q : Y × (ι → ℂ) => (c q.1,q.2)) (𝓝 (p,0)) (𝓝 (c p,0)) :=
    ((c.continuousAt hp).tendsto.comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
  have ht := hh.comp hi
  apply (((c.tendsto_symm hp).comp (continuousAt_fst.tendsto.comp ht)).prodMk_nhds (continuousAt_snd.tendsto.comp ht)).congr'
  filter_upwards [continuousAt_fst.eventually (c.eventually_left_inverse hp),
    D.in_chart j k p hj hk] with q h h'
  change (c.symm (c (D.base j k (c.symm (c q.1),q.2))),D.normal j k (c.symm (c q.1),q.2)) = _
  rw [h,c.left_inv h']

theorem bound (hj : p ∈ U j) (hk : p ∈ U k) :
    D.normal j k =O[𝓝 (p,0)] (fun q => ‖q.2‖) := by
  let c := (A.chart p).e
  have hp : p ∈ c.source := A.mem p
  let g := localMap A p (fun y z => D.normal j k (y,z))
  have ha : AnalyticAt ℂ g (c p,0) := analyticAt_snd.comp (D.analytic j k p hj hk)
  obtain ⟨K,S,hS,hK⟩ := (ha.contDiffAt (n := 1)).exists_lipschitzOnWith
  have ht : Tendsto (fun q : Y × (ι → ℂ) => (c q.1,q.2)) (𝓝 (p,0)) (𝓝 (c p,0)) :=
    ((c.continuousAt hp).tendsto.comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
  refine IsBigO.of_bound K ?_
  filter_upwards [ht hS,((continuousAt_fst.tendsto.comp ht).prodMk_nhds tendsto_const_nhds) hS,
    continuousAt_fst.eventually (c.eventually_left_inverse hp),
    continuousAt_fst.eventually ((U j).isOpen.eventually_mem hj),
    continuousAt_fst.eventually ((U k).isOpen.eventually_mem hk)] with q h h' hq hj' hk'
  have hdist := hK.dist_le_mul (c q.1,q.2) h (c q.1,0) h'
  change dist (D.normal j k (c.symm (c q.1),q.2)) (D.normal j k (c.symm (c q.1),0)) ≤ _ at hdist
  rw [hq,D.normal_zero j k q.1 hj' hk',dist_zero_right,Prod.dist_eq,dist_self,
    dist_zero_right,max_eq_right (norm_nonneg _)] at hdist
  rwa [Real.norm_of_nonneg (norm_nonneg _)]

theorem first (hj : p ∈ U j) (hk : p ∈ U k) (v : ι → ℂ) :
    Scaled (fun t => D.normal j k (p,t • v)) ((transition N j k p)⁻¹ • v) := by
  have h : HasDerivAt (fun t : ℂ => t • v) v 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℂ)).smul_const v
  have hd := D.derivative j k p hj hk
  rw [← zero_smul ℂ v] at hd
  have ht := (hd.comp_hasDerivAt 0 h).tendsto_slope_zero
  simpa only [Scaled,Function.comp_apply,zero_add,zero_smul,D.normal_zero j k p hj hk,
    sub_zero,smul_apply,ContinuousLinearMap.id_apply] using ht

def coordinates : Coordinates N ι where
  base := D.base
  normal := D.normal
  along _ _ _ := D.along
  bound _ _ _ := D.bound
  first _ _ _ := D.first

theorem hol : HolChanges A D.coordinates :=
  ⟨D.base_zero,D.normal_zero,D.analytic⟩

end HolomorphicCoordinates

end
end KT3.VectorJet

#print axioms KT3.VectorJet.HolomorphicCoordinates.along
#print axioms KT3.VectorJet.HolomorphicCoordinates.bound
#print axioms KT3.VectorJet.HolomorphicCoordinates.first
#print axioms KT3.VectorJet.HolomorphicCoordinates.hol
