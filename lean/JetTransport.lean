import JetVectorIdeal
import ANNS.ChapterIII.FiberProductCalculus

/-! # Changing the base coordinate while preserving the normalized first jet -/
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

variable {K : Type} {V : K → Opens Y} {a b : K} {i : J} {W Z : Opens Y}
    {D : HolomorphicCoordinates A N ι} {x y : PatchMap ι Y}

def change (D : HolomorphicCoordinates A N ι) (i j : J) (q : Y × (ι → ℂ)) :=
  (D.base i j q,D.normal i j q)

def transport (D : HolomorphicCoordinates A N ι) (i j : J) (x : PatchMap ι Y) :
    PatchMap ι Y :=
  fun p z => transition N i j p • x (D.base i j (p,z)) (D.normal i j (p,z))

omit [Nonempty ι] in
theorem transport_regular (D : HolomorphicCoordinates A N ι)
    (hi : p ∈ U i) (hj : p ∈ U j) (h : Regular A x p) :
    Regular A (transport D i j x) p := by
  let c := (A.chart p).e
  let T := chartChange A p (D.base i j) (D.normal i j)
  have hp : p ∈ c.source := A.mem p
  have ht : AnalyticAt ℂ T (c p,0) := D.analytic i j p hi hj
  have he : T (c p,0) = (c p,0) := by
    simp only [T,chartChange,c,c.left_inv hp,D.base_zero i j p hi hj,D.normal_zero i j p hi hj]
  have ha : AnalyticAt ℂ (localMap A p x) (c p,0) := h
  have hs : Tendsto (fun z : ComplexTangent.H (A.chart p).dim × (ι → ℂ) =>
      (c.symm z.1,z.2)) (𝓝 (c p,0)) (𝓝 (p,0)) :=
    ((c.tendsto_symm hp).comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
  have hm := (D.along hi hj).comp hs
  have hconst : AnalyticAt ℂ (fun _ : ComplexTangent.H (A.chart p).dim × (ι → ℂ) =>
      transition N i j p) (c p,0) := analyticAt_const
  apply (hconst.smul (ha.comp_of_eq ht he)).congr
  filter_upwards [(continuousAt_fst.tendsto.comp hm).eventually (c.open_source.eventually_mem hp),
    (continuousAt_fst.tendsto.comp hs).eventually (Overlap.eventual_transition N hi hj)] with z hz h'
  change transition N i j p • x (c.symm (c (D.base i j (c.symm z.1,z.2))))
    (D.normal i j (c.symm z.1,z.2)) = transition N i j (c.symm z.1) • _
  change transition N i j (c.symm z.1) = _ at h'
  change D.base i j (c.symm z.1,z.2) ∈ c.source at hz
  rw [c.left_inv hz,h']

omit [Nonempty ι] in
theorem derivative_close {f g : (ι → ℂ) → ι → ℂ} {L : (ι → ℂ) →L[ℂ] (ι → ℂ)}
    (h : Close f g 0) (he : f 0 = g 0) (hg : HasFDerivAt g L 0) :
    HasFDerivAt f L 0 := by
  have ht := isLittleO_pow_sub_pow_sub (0 : ι → ℂ) (by decide : 1 < 2)
  simp only [sub_zero,pow_one] at ht
  unfold Close at h
  have ho := (h.trans_isLittleO ht).of_norm_right (g' := fun z : ι → ℂ => z)
  apply hasFDerivAt_iff_isLittleO.mpr
  rw [he]
  have hd := hasFDerivAt_iff_isLittleO.mp hg
  simp only [sub_zero] at hd ⊢
  refine (ho.add hd).congr' ?_ EventuallyEq.rfl
  filter_upwards with z
  abel

omit [Nonempty ι] in
theorem tangent_transport (D : HolomorphicCoordinates A N ι)
    (hu : Tangent A W x) (hW : W ≤ U j) :
    Tangent A (U i ⊓ W) (transport D i j x) := by
  intro p hp
  have hi := hp.1
  have hj := hW hp.2
  have h := hu p hp.2
  have hn := D.normal_zero i j p hi hj
  refine ⟨transport_regular D hi hj h.1,?_,?_⟩
  · simp only [transport,hn,D.base_zero i j p hi hj,h.2.1,smul_zero]
  let t := transition N i j p
  let g := fun z : ι → ℂ => t • D.normal i j (p,z)
  have hg : HasFDerivAt g (ContinuousLinearMap.id ℂ (ι → ℂ)) 0 := by
    have hd := (D.derivative i j p hi hj).const_smul t
    rwa [smul_inv_smul₀ (transition_ne N i j p)] at hd
  refine derivative_close (g := g) ?_ ?_ hg
  · have h₀ : (fun q : Y × (ι → ℂ) => x q.1 q.2 - q.2)
        =O[𝓝 (p,0)] (fun q => ‖q.2‖ ^ (0+2)) := by
      refine (coeff_expansion hu hp.2 0).congr' ?_ EventuallyEq.rfl
      filter_upwards with q
      ext l
      simp [part_apply]
    have hs : Tendsto (fun z : ι → ℂ => (p,z)) (𝓝 0) (𝓝 (p,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hb := ((h₀.comp_tendsto (D.along hi hj)).trans
      ((D.bound hi hj).norm_left.pow (0+2))).const_smul_left t
    refine (hb.comp_tendsto hs).congr' ?_ EventuallyEq.rfl
    filter_upwards with z
    simp only [Pi.smul_apply,Function.comp_apply,smul_sub]
    rfl
  · simp only [g,t,transport,hn,D.base_zero i j p hi hj,h.2.1]

end
end KT3.VectorJet
#print axioms KT3.VectorJet.transport_regular
#print axioms KT3.VectorJet.derivative_close
#print axioms KT3.VectorJet.tangent_transport
