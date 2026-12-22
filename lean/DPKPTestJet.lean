import DPKPJet
import DPKPJetBasis
import DPKPParts
import DPKPProduct

/-! # Base-point jets of products in the last ideal -/

open CategoryTheory TopologicalSpace Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed Descent Descent.Frame
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle
open scoped Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8200
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Hilbert
noncomputable section

open HolBundle.Presentation HolBundle.Presentation.Hodge
open Tangent AnalyticGeometry KodairaEmbedding

open CategoryTheory.Limits CurveIndex OrderedCech OrderedCech.Comparison
attribute [local instance] ANNS.ChapterII.sections_additive

open Filter Set ComplexTangent Down.Bertini
open scoped Topology

variable {T : Stage} {r : ℕ} (b : T.A.Pure (r+2))
    (s : Fin (r+2) → sec T.L.sheaf ⊤) {p : T.X} {W : Opens T.X}
    (a : Frame T.L.sheaf W) (hw : p ∈ W)

include hw in
theorem jet_kills (hp : Base T p) (v : H (r+2))
    (hv : fderiv ℂ (components s a ∘ (b.coord p).symm) (b.coord p p) v = 0)
    (k : ℕ) {U : Opens T.X} (e : (Line.power T.L (k+1)).data.Frame U)
    (hu : p ∈ U) :
    part s (r+2) (k+1) ≤ LinearMap.ker (jetMap b (Line.power T.L (k+1)) e hu v) := by
  rw [part]
  refine iSup_le fun i => iSup_le fun _ => ?_
  rintro _ ⟨u,rfl⟩
  obtain ⟨f,hf,he⟩ := times_local (s i) k u a hw e hu
  have hz : components s a p i = 0 := hp (s i) W a hw
  let c := b.coord p
  let F := components s a ∘ c.symm
  have hc : p ∈ c.source := b.mem p
  have hF : AnalyticAt ℂ F (c p) :=
    (Atlas.good_iff (b.admitted p) hc).mp (components_good s a hw)
  have hg : AnalyticAt ℂ (f ∘ c.symm) (c p) :=
    (Atlas.good_iff (b.admitted p) hc).mp hf
  let P : H (r+2) →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hP := P.hasFDerivAt.comp (c p) hF.differentiableAt.hasFDerivAt
  have h' : (fun y => evalFrame (Line.power T.L (k+1)) e y (times (s i) k u)) ∘ c.symm
      =ᶠ[𝓝 (c p)] (P ∘ F) * (f ∘ c.symm) := by
    filter_upwards [(c.tendsto_symm hc).eventually he] with z hz₁
    exact hz₁
  rw [LinearMap.mem_ker,jetMap_apply]
  apply Prod.ext
  · change evalFrame _ _ _ _ = 0
    exact he.self_of_nhds.trans (by change components s a p i * f p = 0; rw [hz,zero_mul])
  change fderiv ℂ _ (c p) v = 0
  have hz' : P (F (c p)) = 0 := by
    change components s a (c.symm (c p)) i = 0
    rwa [c.left_inv hc]
  rw [h'.fderiv_eq,(hP.mul hg.differentiableAt.hasFDerivAt).fderiv]
  change fderiv ℂ F (c p) v = 0 at hv
  simp [hz',hv]

theorem base_simple [T2Space T.X] [CompactSpace T.X] (hc : Complete s) (hp : Base T p)
    (k : ℕ) (hd : quotientDim s (r+2) (k+1) = 1)
    (h : Interpolates (Line.power T.L (k+1))) : Simple b p := by
  let L := Line.power T.L (k+1)
  let _ := finite_global L
  obtain ⟨j,hj⟩ := L.data.cover p
  let e := L.data.localFrame j
  obtain ⟨V,hV,⟨d⟩⟩ := slice_frame T.L.rank p
  apply simple_of_injective b s hc d hV
  intro u w huw
  by_contra hn
  have hv : fderiv ℂ (components s d ∘ (b.coord p).symm) (b.coord p p) (u-w) = 0 := by
    rw [map_sub,huw,sub_self]
  exact pair_test _ hd _ (jetMap_onto b L e hj (u-w) h (sub_ne_zero.mpr hn))
    (jet_kills b s d hV hp _ hv k e hj)

end
end KT3.CI.DP.Hilbert
#print axioms KT3.CI.DP.Hilbert.jet_kills
#print axioms KT3.CI.DP.Hilbert.base_simple
