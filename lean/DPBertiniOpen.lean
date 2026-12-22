import DPBertiniShift
import DPGenericMatrix

/-! # Openness of transversality in the point and the coefficients -/
open CategoryTheory TopologicalSpace Filter Set Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ComplexTangent
open Descent Descent.Frame HolBundle AnalyticGeometry.Cartier.Pullback
open scoped Topology Classical
attribute [local instance] OrderedCech.has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

namespace KT3.CI.DP.Down
noncomputable section

open AnalyticGeometry
namespace Bertini

variable {T : Stage} {n m r N : ℕ} {x : T.X} {U : Opens T.X}


variable (b : T.A.Pure N) (s : Fin n → sec T.L.sheaf ⊤)

theorem local_formula (A : Fin m → H n) (a : Frame T.L.sheaf U) (hx : x ∈ U) :
    components (combine s A) a =ᶠ[𝓝 x] applyMatrix A ∘ components s a := by
  filter_upwards [U.isOpen.eventually_mem hx] with y hy
  funext j
  exact combination s A a hy j

theorem deriv_formula (A : Fin m → H n) (a : Frame T.L.sheaf U) (hx : x ∈ U)
    {c : OpenPartialHomeomorph T.X (H N)} (hc : T.A.Admits ⟨N,c⟩) (h : x ∈ c.source) :
    fderiv ℂ (components (combine s A) a ∘ c.symm) (c x) =
      (applyMatrix A).comp (fderiv ℂ (components s a ∘ c.symm) (c x)) := by
  have hd := (Atlas.good_iff hc h).mp (components_good s a hx)
  rw [((local_formula s A a hx).comp_tendsto (c.tendsto_symm h)).fderiv_eq]
  exact ((applyMatrix A).hasFDerivAt.comp _ hd.differentiableAt.hasFDerivAt).fderiv

theorem regular_open (m : ℕ) :
    IsOpen {p : T.X × (Fin m → H n) | RegularAt b (combine s p.2) p.1} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨U,a,hu,hr⟩
  by_cases hz : components (combine s p.2) a p.1 = 0
  · let c := b.coord p.1
    have hx : p.1 ∈ c.source := b.mem p.1
    let f := components s a ∘ c.symm
    have hf : AnalyticAt ℂ f (c p.1) :=
      (Atlas.good_iff (b.admitted p.1) hx).mp (components_good s a hu)
    let D := fun q : T.X × (Fin m → H n) => (applyMatrix q.2).comp (fderiv ℂ f (c q.1))
    have hder : ContinuousAt (fun y => fderiv ℂ f (c y)) p.1 :=
      ((hf.contDiffAt (n := 1)).continuousAt_fderiv (by simp)).comp (c.continuousAt hx)
    have hc : ContinuousAt D p :=
      (continuous_applyMatrix.comp continuous_snd).continuousAt.clm_comp
        (hder.comp continuousAt_fst)
    have hd := hr hz
    rw [deriv_formula s p.2 a hu (b.admitted p.1) hx] at hd
    filter_upwards [eventually_surj hc hd,continuousAt_fst (U.isOpen.mem_nhds hu),
      continuousAt_fst (c.open_source.mem_nhds hx)] with q hq hu' hx'
    refine ⟨U,a,hu',fun _ => ?_⟩
    have hs : Function.Surjective (fderiv ℂ (components (combine s q.2) a ∘ c.symm) (c q.1)) := by
      rw [deriv_formula s q.2 a hu' (b.admitted p.1) hx']
      exact hq
    rw [chart_derivative (n := N) (c := c) (b.admitted p.1) (b.admitted q.1) hx'
      (b.mem q.1) (components_good (combine s q.2) a hu')] at hs
    intro w
    obtain ⟨v,hv⟩ := hs w
    exact ⟨_,hv⟩
  have hc : ContinuousAt (fun q : T.X × (Fin m → H n) =>
      applyMatrix q.2 (components s a q.1)) p :=
    (continuous_applyMatrix.comp continuous_snd).continuousAt.clm_apply
      ((components_good s a hu).continuousAt.comp continuousAt_fst)
  rw [(local_formula s p.2 a hu).eq_of_nhds] at hz
  filter_upwards [hc.eventually_ne hz,continuousAt_fst (U.isOpen.mem_nhds hu)] with q hq hu'
  refine ⟨U,a,hu',fun e => ?_⟩
  exact False.elim (hq ((local_formula s q.2 a hu').eq_of_nhds.symm.trans e))

end Bertini
end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Bertini.local_formula
#print axioms KT3.CI.DP.Down.Bertini.deriv_formula
#print axioms KT3.CI.DP.Down.Bertini.regular_open
