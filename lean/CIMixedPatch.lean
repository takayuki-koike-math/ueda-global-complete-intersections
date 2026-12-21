import CIOverlapAnalytic
import CILineRigidity
import JetTransportGlue

/-! # Products in unrelated frames and the normalized first derivative -/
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
    {D : LineAtlas i r} {E : D.Reframe} {p : Y}

namespace Patch
variable {e : Y → X} {U V : Opens Y}
    (P : Patch A AX e U n r) (Q : Patch A AX e V n r)

def mixed (q : Y × H r) := Q.toProd (P.fromProd q)

theorem mixed_zero (hj : p ∈ U) (hk : p ∈ V) :
    P.mixed Q (p,0) = (p,0) := by
  rw [mixed,P.from_zero hj,Q.to_zero hk]

theorem mixed_along (hj : p ∈ U) (hk : p ∈ V) :
    Tendsto (P.mixed Q) (𝓝 (p,0)) (𝓝 (p,0)) :=
  (Q.to_tendsto hk).comp (P.from_tendsto hj)

theorem mixed_bound (hj : p ∈ U) (hk : p ∈ V) :
    (fun q => (P.mixed Q q).2) =O[𝓝 (p,0)] (fun q => ‖q.2‖) := by
  let c := (A.chart p).e
  have hp : p ∈ c.source := A.mem p
  let g := localMap A p (fun y z => (P.mixed Q (y,z)).2)
  have ha : AnalyticAt ℂ g (c p,0) := analyticAt_snd.comp
    (f := chartChange A p (fun q => (P.mixed Q q).1) (fun q => (P.mixed Q q).2))
    (P.analytic Q hj hk)
  obtain ⟨K,S,hS,hK⟩ := (ha.contDiffAt (n := 1)).exists_lipschitzOnWith
  have ht : Tendsto (fun q : Y × H r => (c q.1,q.2)) (𝓝 (p,0)) (𝓝 (c p,0)) :=
    ((c.continuousAt hp).tendsto.comp continuousAt_fst.tendsto).prodMk_nhds continuousAt_snd.tendsto
  refine IsBigO.of_bound K ?_
  filter_upwards [ht hS,((continuousAt_fst.tendsto.comp ht).prodMk_nhds tendsto_const_nhds) hS,
    continuousAt_fst.eventually (c.eventually_left_inverse hp),
    continuousAt_fst.eventually (U.isOpen.eventually_mem hj),
    continuousAt_fst.eventually (V.isOpen.eventually_mem hk)] with q h h' hq hj' hk'
  have hdist := hK.dist_le_mul (c q.1,q.2) h (c q.1,0) h'
  change dist (P.mixed Q (c.symm (c q.1),q.2)).2 (P.mixed Q (c.symm (c q.1),0)).2 ≤ _ at hdist
  rw [hq,P.mixed_zero Q hj' hk',dist_zero_right,Prod.dist_eq,dist_self,
    dist_zero_right,max_eq_right (norm_nonneg _)] at hdist
  rwa [Real.norm_of_nonneg (norm_nonneg _)]

theorem mixed_comp {W : Opens Y} (R : Patch A AX e W n r) (hj : p ∈ U) (hk : p ∈ V) :
    ∀ᶠ q in 𝓝 (p,0), Q.mixed R (P.mixed Q q) = P.mixed R q := by
  filter_upwards [(P.from_tendsto hj).eventually (Q.from_to hk)] with q hq
  simp only [mixed,hq]

theorem mixed_first {f : X → ℂ} (hj : p ∈ U) (hf : AX.Good f (e p))
    (hn : f (e p) ≠ 0)
    (he : ∀ᶠ x in 𝓝 (e p), (P.toProd x).2 = f x • (Q.toProd x).2) :
    HasFDerivAt (fun z => f (e p) • (P.mixed Q (p,z)).2) (ContinuousLinearMap.id ℂ (H r)) 0 := by
  let g (z : H r) := f (P.fromProd (p,z))
  have hg : AnalyticAt ℂ g 0 := P.pull_fiber hj hf
  have h0 : g 0 = f (e p) := by unfold g; rw [P.from_zero hj]
  have hd := ((hg.inv (h0.symm ▸ hn)).differentiableAt.hasFDerivAt.smul
    (hasFDerivAt_id (𝕜 := ℂ) (0 : H r))).const_smul (f (e p))
  have hd' : HasFDerivAt (fun z => f (e p) • (g z)⁻¹ • z) (ContinuousLinearMap.id ℂ (H r)) 0 := by
    simpa [h0,smul_inv_smul₀ hn] using hd
  apply hd'.congr_of_eventuallyEq
  have ht : Tendsto (fun z : H r => (p,z)) (𝓝 0) (𝓝 (p,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (P.to_from hj),ht.eventually ((P.from_tendsto hj).eventually he),
    hg.continuousAt.eventually_ne (show g 0 ≠ 0 by rwa [h0])] with z ez h hz
  rw [ez] at h
  change z = g z • (P.mixed Q (p,z)).2 at h
  rw [show (g z)⁻¹ • z = (P.mixed Q (p,z)).2 from
    (congrArg ((g z)⁻¹ • ·) h).trans (inv_smul_smul₀ hz _)]


end Patch
end
end KT3.CI
#print axioms KT3.CI.Patch.mixed_zero
#print axioms KT3.CI.Patch.mixed_along
#print axioms KT3.CI.Patch.mixed_bound
#print axioms KT3.CI.Patch.mixed_comp
#print axioms KT3.CI.Patch.mixed_first
