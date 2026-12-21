import CIMixedPatch
import CIAtlas

/-! # Pulling defining systems from a second cover by the mixed frame ratios -/
open CategoryTheory TopologicalSpace Filter Asymptotics
open scoped Topology Classical
open ANNS.ChapterII ANNS.ChapterII.Ringed OrderedCech OrderedCech.Comparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
open KT3.VectorJet
open ANNS.ChapterIII.ComplexTangent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 65536

namespace KT3.CI
noncomputable section
variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {i : A.object ⟶ AX.object} {n r m : ℕ}
    {D : LineAtlas i r} {p : Y}
namespace Cover
variable {J K : Type} {U : J → Opens Y} {V : K → Opens Y}
    (P : Cover D n U) (E : D.Reframe) (Q : Cover E.atlas n V) {j k : J} {a b : K}
    {x y : PatchMap (Fin r) Y}

abbrev between (j : J) (a : K) := (P.chart j).mixed (Q.chart a)
abbrev scale (j : J) (a : K) := E.phase (P.g j) (Q.g a)

def move (j : J) (a : K) (x : PatchMap (Fin r) Y) : PatchMap (Fin r) Y :=
  fun p z => P.scale E Q j a p •
    x (P.between E Q j a (p,z)).1 (P.between E Q j a (p,z)).2

theorem scale_first (hj : p ∈ U j) (ha : p ∈ V a) :
    HasFDerivAt (fun z => P.scale E Q j a p • (P.between E Q j a (p,z)).2)
      (ContinuousLinearMap.id ℂ (H r)) 0 := by
  have h := P.sub j p hj
  have h' := Q.sub a p ha
  apply (P.chart j).mixed_first (Q.chart a) hj (E.cross_good h h') (E.cross_ne h h')
  filter_upwards [P.normal j p hj,Q.normal a p ha,
    (D.G _).isOpen.eventually_mem h,(E.G _).isOpen.eventually_mem h'] with w he he' hw hw'
  rw [he,he',E.change hw hw']

variable [CompactSpace Y] [ConnectedSpace Y]

theorem scale_const (hj : p ∈ U j) (ha : p ∈ V a) :
    ∀ᶠ y in 𝓝 p, P.scale E Q j a y = P.scale E Q j a p :=
  E.phase_const (P.sub j p hj) (Q.sub a p ha)

theorem move_regular (hj : p ∈ U j) (ha : p ∈ V a) (h : Regular A x p) :
    Regular A (P.move E Q j a x) p := by
  let c := (A.chart p).e
  let M := P.between E Q j a
  let T := chartChange A p (fun z => (M z).1) (fun z => (M z).2)
  have hp : p ∈ c.source := A.mem p
  have ht : AnalyticAt ℂ T (c p,0) := (P.chart j).analytic (Q.chart a) hj ha
  have hz : M (p,0) = (p,0) := (P.chart j).mixed_zero (Q.chart a) hj ha
  have he : T (c p,0) = (c p,0) := by
    simp only [T,chartChange,c,c.left_inv hp,hz]
  have hx : AnalyticAt ℂ (localMap A p x) (c p,0) := h
  have hs : Tendsto (fun z : H (A.chart p).dim × H r => (c.symm z.1,z.2))
      (𝓝 (c p,0)) (𝓝 (p,0)) :=
    ((c.tendsto_symm hp).comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
  have hm : Tendsto M (𝓝 (p,0)) (𝓝 (p,0)) := (P.chart j).mixed_along (Q.chart a) hj ha
  have hconst : AnalyticAt ℂ (fun _ : H (A.chart p).dim × H r =>
      P.scale E Q j a p) (c p,0) := analyticAt_const
  apply (hconst.smul (hx.comp_of_eq ht he)).congr
  filter_upwards [(continuousAt_fst.tendsto.comp (hm.comp hs)).eventually
      (c.open_source.eventually_mem hp),
    (continuousAt_fst.tendsto.comp hs).eventually (P.scale_const E Q hj ha)] with z hz h'
  change P.scale E Q j a p • x (c.symm (c (M (c.symm z.1,z.2)).1))
    (M (c.symm z.1,z.2)).2 = P.scale E Q j a (c.symm z.1) • _
  change P.scale E Q j a (c.symm z.1) = _ at h'
  change (M (c.symm z.1,z.2)).1 ∈ c.source at hz
  rw [c.left_inv hz,h']

theorem move_tangent (j : J) (a : K) (hu : Tangent A (V a) x) :
    Tangent A (U j ⊓ V a) (P.move E Q j a x) := by
  intro p hp
  have h := hu p hp.2
  have hn := (P.chart j).mixed_zero (Q.chart a) hp.1 hp.2
  refine ⟨P.move_regular E Q hp.1 hp.2 h.1,?_,?_⟩
  · simp only [move,between,hn,h.2.1,smul_zero]
  refine derivative_close ?_ ?_ (P.scale_first E Q hp.1 hp.2)
  · have h₀ : (fun q : Y × H r => x q.1 q.2 - q.2)
        =O[𝓝 (p,0)] (fun q => ‖q.2‖ ^ (0+2)) := by
      refine (coeff_expansion hu hp.2 0).congr' ?_ EventuallyEq.rfl
      filter_upwards with q
      ext l
      simp [part_apply]
    have hs : Tendsto (fun z : H r => (p,z)) (𝓝 0) (𝓝 (p,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    have hb := ((h₀.comp_tendsto ((P.chart j).mixed_along (Q.chart a) hp.1 hp.2)).trans
      (((P.chart j).mixed_bound (Q.chart a) hp.1 hp.2).norm_left.pow (0+2))).const_smul_left
      (P.scale E Q j a p)
    refine (hb.comp_tendsto hs).congr' ?_ EventuallyEq.rfl
    filter_upwards with z
    simp only [Pi.smul_apply,Function.comp_apply,smul_sub]
    rfl
  · simp only [move,between,hn,h.2.1]


end Cover
end
end KT3.CI
#print axioms KT3.CI.Cover.scale_first
#print axioms KT3.CI.Cover.scale_const
#print axioms KT3.CI.Cover.move_regular
#print axioms KT3.CI.Cover.move_tangent
