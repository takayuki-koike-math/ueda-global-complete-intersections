import DPKPCutRestrict

/-! # Rank at a base point lifted through a fundamental divisor -/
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

open AnalyticGeometry KT3.IdealSequence

namespace Bertini
variable {S T : Stage} {d n : ℕ}

variable (C : Cut S T (n+1)) (p : S.X) (t : sec T.L.sheaf ⊤)
    {W : Opens T.X} (a : Frame T.L.sheaf W) (ha : C.i.val.base p ∈ W)

include ha in
theorem rank_in_kernel [CompactSpace T.X] [ConnectedSpace T.X]
    (ht : t ≠ 0) (h : cutMap C t = 0) :
    Function.Surjective (fderiv ℂ (components (fun _ : Fin 1 => t) a ∘
      (C.large.coord (C.i.val.base p)).symm) (C.large.coord (C.i.val.base p) (C.i.val.base p))) := by
  obtain ⟨z,he⟩ := cut_kernel C ht h
  let f := components (fun _ : Fin 1 => t) a
  let g := components (fun _ : Fin 1 => C.definingSection) a
  let x : T.X := C.i.val.base p
  let c := C.large.coord x
  have hc : x ∈ c.source := C.large.mem x
  have heq : g =ᶠ[𝓝 x] z • f := by
    filter_upwards [W.isOpen.eventually_mem ha] with y hy
    funext j
    change components (fun _ : Fin 1 => C.definingSection) a y j =
      z * components (fun _ : Fin 1 => t) a y j
    rw [components_val _ a le_rfl ⟨y,hy⟩ j,components_val _ a le_rfl ⟨y,hy⟩ j,he]
    exact coordValue_scalar a ⟨y,hy⟩ z t
  have hf : AnalyticAt ℂ (f ∘ c.symm) (c x) :=
    (Atlas.good_iff (C.large.admitted x) hc).mp (components_good _ a ha)
  have eq : fderiv ℂ (g ∘ c.symm) (c x) = z • fderiv ℂ (f ∘ c.symm) (c x) := by
    rw [(heq.comp_tendsto (c.tendsto_symm hc)).fderiv_eq]
    exact (hf.differentiableAt.hasFDerivAt.const_smul z).fderiv
  have hd : Function.Surjective (fderiv ℂ (g ∘ c.symm) (c x)) := (C.simple.at_frame p a ha).2
  rw [eq] at hd
  intro v
  obtain ⟨w,hw⟩ := hd v
  exact ⟨z • w,(map_smul _ _ _).trans hw⟩

include ha in
theorem rank_from_trace
    (e : S.L.sheaf ≅ FlatIdeal.pull C.i T.L.sheaf)
    (hb : Base S p) (hs : Simple C.small p) (h : traceSection C e t ≠ 0) :
    Function.Surjective (fderiv ℂ (components (fun _ : Fin 1 => t) a ∘
      (C.large.coord (C.i.val.base p)).symm) (C.large.coord (C.i.val.base p) (C.i.val.base p))) := by
  let f : S.X → T.X := C.i.val.base
  let u := traceSection C e t
  let w := components (fun _ : Fin 1 => t) a
  let v := components (fun _ : Fin 1 => u) ((tracePair C e t).along a)
  obtain ⟨V,b,hb',hd⟩ := hs u h
  have hv : Function.Surjective (fderiv ℂ (v ∘ (C.small.coord p).symm)
      (C.small.coord p p)) := by
    apply components_surj _ _ b C.small (show p ∈ FlatIdeal.pre C.i W from ha) hb' _ hd
    funext j
    rw [Subsingleton.elim j 0]
    exact (Strict.zero_iff _ b hb' 0).mp (hb u)
  let c := C.large.coord (f p)
  let d := C.small.coord p
  have h₁ : f p ∈ c.source := C.large.mem _
  have h₂ : p ∈ d.source := C.small.mem _
  let L := (c ∘ f) ∘ d.symm
  have hf : S.A.RegularAt T.A f p := Atlas.regular_of_morphism C.i p
  have hL : AnalyticAt ℂ L (d p) := (Atlas.good_iff (C.small.admitted p) h₂).mp
    ((Atlas.good_chart (C.large.admitted _) h₁).comp hf)
  have h₃ : L (d p) = c (f p) := by simp only [L,Function.comp_apply,d.left_inv h₂]
  have hw : AnalyticAt ℂ (w ∘ c.symm) (c (f p)) :=
    (Atlas.good_iff (C.large.admitted _) h₁).mp (components_good _ a ha)
  have he : v ∘ d.symm =ᶠ[𝓝 (d p)] (w ∘ c.symm) ∘ L := by
    filter_upwards [(d.tendsto_symm h₂).eventually
      (hf.1.eventually ((c.open_source.eventually_mem h₁).and (W.isOpen.eventually_mem ha)))]
      with z hz
    simp only [L,Function.comp_apply,c.left_inv hz.1]
    exact trace_value C e t a hz.2
  have h₄ : DifferentiableAt ℂ (w ∘ c.symm) (L (d p)) := by
    rw [h₃]
    exact hw.differentiableAt
  have hV : Function.Surjective (fderiv ℂ (v ∘ d.symm) (d p)) := hv
  rw [he.fderiv_eq,fderiv_comp _ h₄ hL.differentiableAt,h₃] at hV
  intro y
  obtain ⟨z,hz⟩ := hV y
  exact ⟨_,hz⟩

end Bertini
end
end KT3.CI.DP.Down
#print axioms KT3.CI.DP.Down.Bertini.rank_in_kernel
#print axioms KT3.CI.DP.Down.Bertini.rank_from_trace
