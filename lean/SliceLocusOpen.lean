import SliceLocusFrame
import SliceLocusIncidence

/-! # Openness of the set of regular directions -/
open CategoryTheory TopologicalSpace Filter Set
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterIII
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open Descent Descent.Frame AnalyticGeometry
open scoped Classical Topology
noncomputable section
namespace KT3.CI
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 8000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 65536

variable {X Y : TopCat.{0}} {AX : Atlas X} {A : Atlas Y}
    {n r N : ℕ} {p : Y} {x : X} {U V W : Opens X}
    {M : Modules.Mod AX.object.space.toRingedSpace}

variable (bx : AX.Pure N) (s : Fin (r+1) → Frame.sec M ⊤)

/-- Rank failure is tested in a fixed admitted chart and frame locally. -/
def singularIncidence : Set (X × H r) :=
  {p | p.1 ∈ locus s p.2 ∧ ¬ ∀ (U : Opens X) (a : Frame M U), p.1 ∈ U →
    Function.Surjective (fderiv ℂ (constraints s p.2 a ∘ (bx.coord p.1).symm)
      (bx.coord p.1 p.1))}

theorem closed_singularIncidence (hM : Modules.Invertible M) :
    IsClosed (singularIncidence bx s) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  by_cases hl : p.1 ∈ locus s p.2
  · have hs := Classical.byContradiction (fun h => hp ⟨hl,h⟩)
    obtain ⟨U,h,⟨a⟩⟩ := slice_frame hM p.1
    let c := bx.coord p.1
    have hx : p.1 ∈ c.source := bx.mem p.1
    let f := components s a ∘ c.symm
    have hf : AnalyticAt ℂ f (c p.1) :=
      (Atlas.good_iff (bx.admitted p.1) hx).mp (components_good s a h)
    let D := fun q : X × H r => (sliceProjection q.2).comp (fderiv ℂ f (c q.1))
    have hder : ContinuousAt (fun y => fderiv ℂ f (c y)) p.1 :=
      ((hf.contDiffAt (n := 1)).continuousAt_fderiv (by simp)).comp (c.continuousAt hx)
    have hc : ContinuousAt D p :=
      (continuous_sliceProjection.comp continuous_snd).continuousAt.clm_comp
        (hder.comp continuousAt_fst)
    have hd : Function.Surjective (D p) := by
      have h' := hs U a h
      rw [constraints_deriv s p.2 a bx h] at h'
      exact h'
    filter_upwards [eventually_surj hc hd,continuousAt_fst (U.isOpen.mem_nhds h),
      continuousAt_fst (c.open_source.mem_nhds hx)] with q hq hu hx'
    rintro ⟨hq',hb⟩
    apply hb
    intro V b hv
    apply constraints_surj bx s q.2 b a hv hu hq' (c := c) (bx.admitted p.1) hx'
    have hg : AnalyticAt ℂ f (c q.1) :=
      (Atlas.good_iff (bx.admitted p.1) hx').mp (components_good s a hu)
    have he : fderiv ℂ (constraints s q.2 a ∘ c.symm) (c q.1) = D q :=
      ((sliceProjection q.2).hasFDerivAt.comp _ hg.differentiableAt.hasFDerivAt).fderiv
    rw [he]
    exact hq
  filter_upwards [(closed_incidence s hM).isOpen_compl.mem_nhds
    (show p ∈ {q : X × H r | q.1 ∈ locus s q.2}ᶜ from hl)] with q hq
  exact fun h => hq h.1

/-- Compactness of the ambient space makes projection of the singular
incidence onto parameter space a closed map. -/
theorem open_regular [CompactSpace X] (hM : Modules.Invertible M) :
    IsOpen {v | Regular bx s v} := by
  have he : {v | Regular bx s v}ᶜ = Prod.snd '' singularIncidence bx s := by
    ext v
    constructor
    · intro h
      change ¬ Regular bx s v at h
      unfold Regular at h
      obtain ⟨x,hx⟩ := not_forall.mp h
      obtain ⟨hl,hn⟩ := not_imp.mp hx
      exact ⟨(x,v),⟨hl,hn⟩,rfl⟩
    rintro ⟨p,⟨hl,hn⟩,rfl⟩
    exact fun h => hn (h p.1 hl)
  apply isClosed_compl_iff.mp
  rw [he]
  exact isClosedMap_snd_of_compactSpace _ (closed_singularIncidence bx s hM)

end KT3.CI
end
#print axioms KT3.CI.closed_singularIncidence
#print axioms KT3.CI.open_regular
