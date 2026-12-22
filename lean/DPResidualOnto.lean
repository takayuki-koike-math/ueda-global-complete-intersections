import DPResidualChart

/-! # Transversality in arbitrary coordinates above the center -/
open TopologicalSpace Filter Set CategoryTheory
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ANNS.Projective Atlas ProjectiveAtlas PointBlowup Tautological
open scoped Topology Classical LinearAlgebra.Projectivization
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7800
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Strict
noncomputable section
variable {r m n : ℕ}

variable {X : Type} [TopologicalSpace X] [T1Space X] {A : Atlas X} {p : X}
    (c : Center A p r) (f : ProjectiveAtlas.Frame (H (r+1)) r)
    (B : H (r+1) → H (r+1) →L[ℂ] H m) {z : c.space}

theorem good_pair (hz : z ∈ (patch c f).source) (hp : c.proj z = p)
    (hb : AnalyticAt ℂ B 0) : c.atlas.Good (pair c f B) z :=
  (good_residual c f B hz hp hb).prod (good_exceptional c f hz)

theorem pair_onto (hz : z ∈ (patch c f).source) (hp : c.proj z = p)
    (hb : AnalyticAt ℂ B 0) (hs : Function.Surjective (B 0)) (h0 : residual c f B z = 0)
    (a : OpenPartialHomeomorph c.space (H n)) (ha : c.atlas.Admits ⟨n,a⟩)
    (h : z ∈ a.source) :
    Function.Surjective (fderiv ℂ (pair c f B ∘ a.symm) (a z)) := by
  let d := patch c f
  let u := ratios f (c.direction z)
  let x : H r × ℂ := (u,0)
  have hx : pack x = d z := pack_center c f hp
  let b := a ∘ d.symm ∘ (pack (r := r))
  have he : b x = a z := by simp only [b,Function.comp_apply,hx,d.left_inv hz]
  have hv := (Atlas.good_iff (admitted_patch c f) hz).mp (good_chart ha h)
  have hg : AnalyticAt ℂ b x := by
    apply AnalyticAt.comp (g := a ∘ d.symm) (f := pack) _ (pack_good x)
    rwa [hx]
  have hh : AnalyticAt ℂ (pair c f B ∘ a.symm) (b x) := by
    rw [he]
    exact (Atlas.good_iff ha h).mp (good_pair c f B hz hp hb)
  have ht : Tendsto pack (𝓝 x) (𝓝 (d z)) := hx ▸ (pack_good x).continuousAt.tendsto
  have eg : (pair c f B ∘ a.symm) ∘ b =ᶠ[𝓝 x] localPair f B := by
    filter_upwards [ht.eventually (d.open_target.eventually_mem (d.map_source hz)),
      ((d.tendsto_symm hz).comp ht).eventually (a.open_source.eventually_mem h)] with v hv' hv''
    change pair c f B (a.symm (a (d.symm (pack v)))) = _
    change d.symm (pack v) ∈ a.source at hv''
    rw [a.left_inv hv'']
    exact pair_coord c f B v hv'
  have e0 : B 0 (vector f u) = 0 := by
    rw [show vector f u = _ from normalized_ratios c f hz]
    simpa only [residual,hp,c.zero] using h0
  have ds := (hh.differentiableAt.comp x hg.differentiableAt).congr_of_eventuallyEq eg.symm
  have ho : Function.Surjective (fderiv ℂ (localPair f B) x) :=
    joint_onto f (B 0) u hs e0 ds (fun v => by simp only [localPair,zero_smul])
      (fun _ => rfl)
  have eq := eg.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ hh.differentiableAt hg.differentiableAt,he] at eq
  intro y
  obtain ⟨v,hv'⟩ := ho y
  exact ⟨fderiv ℂ b x v,(DFunLike.congr_fun eq _).trans hv'⟩

end
end KT3.CI.DP.Strict
#print axioms KT3.CI.DP.Strict.good_pair
#print axioms KT3.CI.DP.Strict.pair_onto
