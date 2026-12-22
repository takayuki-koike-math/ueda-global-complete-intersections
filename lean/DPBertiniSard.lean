import DPBertiniShift

/-! # Density of regular systems over a nonvanishing locus -/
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


variable [SecondCountableTopology T.X] (b : T.A.Pure N)
    (s : Fin n → sec T.L.sheaf ⊤) (A : Fin m → H n) (k : Fin n)

theorem dense_shift :
    Dense {v | ∀ x ∉ Strict.zeroSet s k, RegularAt b (combine s (shift A k v)) x} := by
  let t := augmented s A k
  have hm := (Sard.thin N m).critical_values b
    (f := affineRatio t) (D := affineDomain t) (fun _ hx => affineRatio_good t hx)
  apply (dense_of_mem_residual hm).mono
  intro v hv x hx
  obtain ⟨W,hw,⟨a⟩⟩ := slice_frame T.L.rank x
  have hn : components t a x 0 ≠ 0 := by
    rw [show t = augmented s A k from rfl,augmented_first]
    exact mt (Strict.zero_iff s a hw k).mpr hx
  have hD : x ∈ affineDomain t := ⟨W,a,hw,hn⟩
  refine ⟨W,a,hw,fun he => ?_⟩
  have hg : components (combine s (shift A k v)) a =ᶠ[𝓝 x] constraints t v a := by
    filter_upwards [W.isOpen.eventually_mem hw] with y hy
    exact shifted s A k v a hy
  have hl : x ∈ locus t v := (mem_locus_iff t v a hw).mpr (hg.eq_of_nhds.symm.trans he)
  rw [(hg.comp_tendsto ((b.coord x).tendsto_symm (b.mem x))).fderiv_eq,
    affineRatio_derivative t b v a hw hn hl]
  apply surj_of_scale hn
  exact Classical.byContradiction fun h =>
    hv ⟨x,⟨hD,h⟩,(affineRatio_fiber t hD v).mpr hl⟩

theorem dense_away (m : ℕ) :
    Dense {A : Fin m → H n | ∀ x ∉ Strict.zeroSet s k, RegularAt b (combine s A) x} := by
  intro A
  have hd := (dense_shift b s A k) 0
  have hc := (continuous_shift A k).continuousAt (x := 0)
  rw [mem_closure_iff_frequently] at hd ⊢
  rw [← shift_zero A k]
  intro h
  exact hd (hc.eventually h)

end Bertini
end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Bertini.dense_shift
#print axioms KT3.CI.DP.Down.Bertini.dense_away
